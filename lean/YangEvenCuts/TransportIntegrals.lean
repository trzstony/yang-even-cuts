import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The scale integrals in §7.2, with the exact uniform bound in the
variance parameter. The cutoff value at z=0 is taken by continuity. -/
namespace YangEvenCuts
open MeasureTheory Set
open scoped Interval

noncomputable def transportScale (ε R z : ℝ) : ℝ :=
  if z ≤ (ε*R)⁻¹ then ε else (z*R)⁻¹

theorem transportScale_eq_min {ε R z : ℝ} (hε : 0 < ε) (hR : 0 < R) (hz : 0 < z) :
    transportScale ε R z = min ε (z*R)⁻¹ := by
  unfold transportScale
  have h : (z*R) > 0 := mul_pos hz hR
  have heR : 0 < ε*R := mul_pos hε hR
  split_ifs with hza
  · rw [min_eq_left]
    rw [← one_div,le_div_iff₀ h]
    have hza' := (le_div_iff₀ heR).mp (by simpa only [one_div] using hza : z ≤ 1/(ε*R))
    nlinarith
  · rw [min_eq_right]
    rw [← one_div,div_le_iff₀ h]
    have hza' := (div_lt_iff₀ heR).mp (by simpa only [one_div] using lt_of_not_ge hza : 1/(ε*R) < z)
    nlinarith

/-- Integral of √R L(z)^2, written with the positive scale parameter
R = √R_paper. The bound holds for all ε,R>0, without an asymptotic. -/
theorem transport_square_integral {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    (∫ z in (0:ℝ)..1, R * (transportScale ε R z)^2) ≤ 2*ε := by
  let a : ℝ := (ε*R)⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos hε hR)
  have hae : a*R*ε = 1 := by dsimp [a]; field_simp
  by_cases h1 : 1 ≤ a
  · have heq : (∫ z in (0:ℝ)..1, R * transportScale ε R z ^ 2) =
        ∫ z in (0:ℝ)..1, R*ε^2 := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le zero_le_one] at hz
      have hz' : z ≤ a := hz.2.trans h1
      change R * (if z ≤ a then ε else (z*R)⁻¹)^2 = R*ε^2
      rw [if_pos hz']
    rw [heq, intervalIntegral.integral_const]
    simp only [sub_zero,one_smul]
    have h := mul_le_mul_of_nonneg_right h1 (show 0≤ R*ε by positivity)
    nlinarith [hae]
  · have h1' : a ≤ 1 := (lt_of_not_ge h1).le
    let f := fun z : ℝ => R * transportScale ε R z ^ 2
    let g := fun z : ℝ => (1/R) * z ^ (-2 : ℤ)
    have hfa : EqOn f (fun _ => R*ε^2) (uIcc 0 a) := by
      intro z hz
      rw [uIcc_of_le ha.le] at hz
      change R * (if z ≤ a then ε else (z*R)⁻¹)^2 = R*ε^2
      rw [if_pos hz.2]
    have hfb : EqOn f g (uIcc a 1) := by
      intro z hz
      rw [uIcc_of_le h1'] at hz
      have hzpos := lt_of_lt_of_le ha hz.1
      by_cases hza : z ≤ a
      · have hza' : z = a := le_antisymm hza hz.1
        subst z
        change R * (if a ≤ a then ε else (a*R)⁻¹)^2 = (1/R)*a^(-2 : ℤ)
        simp only [le_refl,ite_true,zpow_neg,zpow_ofNat]
        have ha0 : a ≠ 0 := ne_of_gt ha
        have hR0 : R ≠ 0 := ne_of_gt hR
        field_simp
        nlinarith [congrArg (fun x : ℝ => x^2) hae]
      · change R * (if z ≤ a then ε else (z*R)⁻¹)^2 = (1/R)*z^(-2 : ℤ)
        simp only [hza,ite_false,zpow_neg,zpow_ofNat]
        field_simp
    have hi₁ : IntervalIntegrable f volume 0 a := by
      exact (intervalIntegrable_const).congr (fun z hz => (hfa (uIoc_subset_uIcc hz)).symm)
    have hg : ContinuousOn g (uIcc a 1) := by
      apply ContinuousOn.const_mul
      apply ContinuousOn.zpow₀ continuousOn_id
      intro z hz
      rw [uIcc_of_le h1'] at hz
      exact Or.inl (ne_of_gt (ha.trans_le hz.1))
    have hi₂ : IntervalIntegrable f volume a 1 :=
      hg.intervalIntegrable.congr (fun z hz => (hfb (uIoc_subset_uIcc hz)).symm)
    change (∫ z in (0:ℝ)..1, f z) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
      intervalIntegral.integral_congr hfa,intervalIntegral.integral_congr hfb,
      intervalIntegral.integral_const]
    change (a-0)*(R*ε^2) + (∫ z in a..1, (1/R)*z^(-2:ℤ)) ≤ _
    rw [intervalIntegral.integral_const_mul, integral_zpow (n := -2)
      (Or.inr ⟨by norm_num, by rw [uIcc_of_le h1']; intro h; exact (not_le_of_gt ha) h.1⟩)]
    norm_num
    have hav : a⁻¹ = ε*R := by simp [a]
    rw [hav]
    have haε : a * (R*ε^2) = ε := by nlinarith [congrArg (fun v : ℝ => v*ε) hae]
    rw [haε]
    have hR0 := ne_of_gt hR
    field_simp
    nlinarith

/-- Gaussian cutoff tail, with the uniform integrable envelope used in
the second scale integral of §7.2. Here c=K²/4. -/
theorem transport_gaussian_tail_pointwise {ε R c z : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hc : 1 ≤ c) (hz : 0 < z) (hz1 : z ≤ 1) :
    R * transportScale ε R z * Real.exp (-c/z^2) ≤ z * Real.exp (-c) := by
  have hz0 := ne_of_gt hz
  have hR0 := ne_of_gt hR
  let u : ℝ := (z^2)⁻¹
  have hu : 1 ≤ u := by
    dsimp [u]
    rw [← one_div,le_div_iff₀ (sq_pos_of_pos hz)]
    nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hz1)]
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hlog : u ≤ Real.exp (u-1) := by linarith [Real.add_one_le_exp (u-1)]
  have h₁ : Real.exp (1-u) ≤ u⁻¹ := by
    rw [show 1-u = -(u-1) by ring,Real.exp_neg]
    exact (inv_le_inv₀ (by positivity) hu0).mpr hlog
  have h₂ : Real.exp (c*(1-u)) ≤ Real.exp (1-u) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hu)]
  have h₃ : Real.exp (-c/z^2) ≤ z^2*Real.exp (-c) := by
    rw [show -c/z^2 = c*(1-u)+(-c) by dsimp [u]; ring,Real.exp_add]
    have h := h₂.trans h₁
    dsimp [u] at h
    rw [inv_inv] at h
    exact mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
  have hsc : R * transportScale ε R z ≤ z⁻¹ := by
    rw [transportScale_eq_min hε hR hz]
    calc
      _ ≤ R*(z*R)⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le
      _ = _ := by field_simp
  have hsc0 : 0 ≤ R * transportScale ε R z := by
    rw [transportScale_eq_min hε hR hz]
    positivity
  calc
    _ ≤ z⁻¹ * (z^2 * Real.exp (-c)) :=
      mul_le_mul hsc h₃ (Real.exp_nonneg _) (by positivity)
    _ = _ := by field_simp

theorem transport_gaussian_tail_integral {ε R c : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hc : 1 ≤ c) :
    (∫ z in (0:ℝ)..1, R * transportScale ε R z * Real.exp (-c/z^2)) ≤
      Real.exp (-c)/2 := by
  let f := fun z : ℝ => R * transportScale ε R z * Real.exp (-c/z^2)
  let g := fun z : ℝ => z * Real.exp (-c)
  have hg : IntervalIntegrable g volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact continuous_id.mul continuous_const
  have hfmeas : Measurable f := by
    have hm : Measurable (fun z : ℝ => transportScale ε R z) := by
      unfold transportScale
      exact Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const ((measurable_id.mul measurable_const).inv)
    exact (measurable_const.mul hm).mul (by fun_prop)
  have hf : IntervalIntegrable f volume 0 1 := by
    apply hg.mono_fun' hfmeas.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    filter_upwards with z hz
    rw [uIoc_of_le zero_le_one] at hz
    have hf0 : 0 ≤ f z := by
      dsimp [f]
      rw [transportScale_eq_min hε hR hz.1]
      exact mul_nonneg (mul_nonneg hR.le (le_min hε.le (inv_nonneg.mpr (mul_nonneg hz.1.le hR.le)))) (Real.exp_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hf0]
    exact transport_gaussian_tail_pointwise hε hR hc hz.1 hz.2
  change (∫ z in (0:ℝ)..1, f z) ≤ _
  calc
    _ ≤ ∫ z in (0:ℝ)..1, g z := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hf hg
      intro z hz
      exact transport_gaussian_tail_pointwise hε hR hc hz.1 hz.2.le
    _ = _ := by
      unfold g
      rw [intervalIntegral.integral_mul_const,integral_id]
      norm_num
      ring

#print axioms transport_gaussian_tail_integral
#print axioms transport_square_integral
end YangEvenCuts
