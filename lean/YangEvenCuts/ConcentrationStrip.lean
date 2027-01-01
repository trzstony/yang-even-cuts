import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.Schwarz

/-! Quantitative analytic narrowing of the strip and the small-disk
perturbation estimate in Lemma 4.2. -/
namespace YangEvenCuts
open Set Metric
open Complex.HadamardThreeLines
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def narrowRadius (a C:ℝ) : ℝ := a/(1+Real.log C)

theorem narrowRadius_pos (a C:ℝ) (ha:0<a) (hC:1≤C) :
    0<narrowRadius a C := by
  unfold narrowRadius
  have h := Real.log_nonneg hC
  positivity

theorem narrowRadius_le (a C:ℝ) (ha:0<a) (hC:1≤C) :
    narrowRadius a C≤a := by
  unfold narrowRadius
  have h := Real.log_nonneg hC
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)

theorem three_lines_narrow (f:ℂ→E) (a C:ℝ) (ha:0<a) (hC:1≤C)
    (hd:Differentiable ℂ f)
    (hbound:∀ z:ℂ, |z.re|≤a → ‖f z‖≤C)
    (hzero:∀ z:ℂ, z.re=0 → ‖f z‖≤1)
    (z:ℂ) (hz:|z.re|≤narrowRadius a C) :
    ‖f z‖≤Real.exp 1 := by
  have hlog := Real.log_nonneg hC
  have hden : 0<1+Real.log C := by positivity
  have hz' := hz.trans (narrowRadius_le a C ha hC)
  have hpow : C^(|z.re|/a)≤Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    have hh : |z.re|/a≤1/(1+Real.log C) := by
      apply (div_le_iff₀ ha).mpr
      simpa [narrowRadius,div_eq_mul_inv,mul_comm] using hz
    have hm := mul_le_mul_of_nonneg_left hh hlog
    have hq : Real.log C*(1/(1+Real.log C))≤1 := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ hden]
      linarith
    exact hm.trans hq
  rcases le_total 0 z.re with h|h
  · have hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 a) := ⟨C,by
      intro r hr; obtain ⟨v,hv,rfl⟩ := hr
      exact hbound v (by rw [abs_of_nonneg hv.1]; exact hv.2)⟩
    have hh := norm_le_interp_of_mem_verticalClosedStrip' ha
      (show z∈verticalClosedStrip 0 a from ⟨h,(le_abs_self _).trans hz'⟩)
      hd.diffContOnCl hb (fun v hv => hzero v hv)
      (fun v hv => hbound v (by change v.re=a at hv; rw [hv,abs_of_pos ha]))
    simp only [Real.one_rpow,one_mul,sub_zero,abs_of_nonneg h] at hh hpow
    exact hh.trans hpow
  · have hb : BddAbove ((norm ∘ f) '' verticalClosedStrip (-a) 0) := ⟨C,by
      intro r hr; obtain ⟨v,hv,rfl⟩ := hr
      exact hbound v (by rw [abs_of_nonpos hv.2]; linarith [hv.1])⟩
    have hh := norm_le_interp_of_mem_verticalClosedStrip' (show -a<0 by linarith)
      (show z∈verticalClosedStrip (-a) 0 from ⟨by linarith [neg_le_abs z.re],h⟩)
      hd.diffContOnCl hb
      (fun v hv => hbound v (by change v.re=-a at hv; rw [hv,abs_neg,abs_of_pos ha]))
      (fun v hv => hzero v hv)
    simp only [Real.one_rpow,mul_one,zero_sub,neg_neg,sub_neg_eq_add,zero_add] at hh
    have he : 1-(z.re+a)/a=|z.re|/a := by rw [abs_of_nonpos h]; field_simp [ha.ne']; ring
    rw [he] at hh
    exact hh.trans hpow

/-- On a smaller disc the bounded analytic family is within 1/8 of
its central value. The Schwarz estimate is an equivalent shortcut
to the manuscript's Cauchy estimate. -/
theorem narrow_disk_perturbation (f:ℂ→E) (a C:ℝ) (ha:0<a) (hC:1≤C)
    (hd:Differentiable ℂ f)
    (hbound:∀ z:ℂ, |z.re|≤a → ‖f z‖≤C)
    (hzero:∀ z:ℂ, z.re=0 → ‖f z‖≤1)
    (z:ℂ) (hz:‖z‖≤narrowRadius a C/(16*Real.exp 1)) :
    ‖f z-f 0‖≤1/8 := by
  let R := narrowRadius a C
  have hR : 0<R := narrowRadius_pos a C ha hC
  have hE : 1≤Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hmaps : MapsTo f (ball (0:ℂ) R) (closedBall (f 0) (2*Real.exp 1)) := by
    intro v hv
    have hv' : ‖v‖<R := mem_ball_zero_iff.mp hv
    have h := three_lines_narrow f a C ha hC hd hbound hzero v
      ((Complex.abs_re_le_norm v).trans hv'.le)
    have h0 := hzero 0 (by simp)
    rw [mem_closedBall,dist_eq_norm]
    linarith [norm_sub_le (f v) (f 0)]
  have hz' : ‖z‖<R := by
    apply lt_of_le_of_lt hz
    change R/(16*Real.exp 1)<R
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.differentiableOn hmaps (mem_ball_zero_iff.mpr hz')
  rw [dist_eq_norm,dist_zero_right] at h
  refine h.trans ?_
  have h' := mul_le_mul_of_nonneg_left hz (show 0≤2*Real.exp 1/R by positivity)
  change 2*Real.exp 1/R*‖z‖≤_
  refine h'.trans_eq ?_
  change 2*Real.exp 1/R*(R/(16*Real.exp 1))=1/8
  field_simp
  <;> ring

end
end YangEvenCuts
