import YangEvenCuts.MajoranaSmallAngleIndices

namespace YangEvenCuts
open scoped BigOperators

theorem smallAngleAt_range (θ:ℝ) (hθ:0<θ) (hθπ:θ≤Real.pi/4) (j:ℕ) :
    0≤smallAngleAt θ j ∧ smallAngleAt θ j≤Real.pi/2 := by
  have hc:0<Real.cos θ:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hs:0<Real.sin θ:=Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  let a:=Real.sin θ*Real.cos θ^j
  have ha:0≤a:=mul_nonneg hs.le (pow_nonneg hc.le _)
  have ha1:a≤1:=by
    unfold a
    calc
      _ ≤ Real.sin θ*1:=mul_le_mul_of_nonneg_left (pow_le_one₀ hc.le (Real.cos_le_one _)) hs.le
      _ ≤ 1:=by simpa using Real.sin_le_one θ
  have ha2:a^2/2≤1/2:=by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
  simpa only [smallAngleAt,abs_of_nonneg ha] using halfFraction_angle_range a ha2

theorem smallAngle_product_find (u:ℝ) (f:ℕ→ℝ) (m:ℕ) (S:Finset ℕ)
    (hu:0<u) (hU:u≤1) (hf:∀j,0<f j ∧ f j≤1)
    (hp:u^(4*m)≤∏ j∈Finset.range m,f j) (hS:S⊆Finset.range m) (hn:S.Nonempty) :
    ∃ j∈S, ((4*m:ℕ):ℝ)/(S.card:ℝ)*Real.log u≤Real.log (f j) := by
  obtain ⟨j,hj,hmax⟩:=Finset.exists_max_image S f hn
  have h₁:∏ j∈Finset.range m,f j≤∏ j∈S,f j:=
    Finset.prod_le_prod_of_subset_of_le_one₀ hS (fun j _=>(hf j).1.le) (fun j _ _=>(hf j).2)
  have h₂:∏ j∈S,f j≤(f j)^S.card:=by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun j _=>(hf j).1.le) hmax
  have hlog:=Real.log_le_log (pow_pos hu _) (hp.trans (h₁.trans h₂))
  rw [Real.log_pow,Real.log_pow] at hlog
  have hcard:0<(S.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hn
  refine ⟨j,hj,?_⟩
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hcard).mpr
  rw [mul_comm (Real.log (f j))]
  exact hlog

/-- Explicit logarithmic estimate before inserting the starting-angle
    lower bound. The constant 2(A+6) comes from the verified cardinality. -/
theorem smallAngle_selection_explicit (y:Reused.Fk (Fin d)) (hy:IsEvenFock y) (hn:‖y‖=1)
    (q L θ:ℝ) (hL:0<L) (hP:L≤q*Real.sin θ^2) (hθ:0<θ) (hθπ:θ≤Real.pi/4) :
    ∃ φ:ℝ,0≤φ ∧ φ≤Real.pi/2 ∧
      Real.exp (2*(Real.log (q*Real.sin θ^2/L)+6)*Real.log (majoranaRotationReturn y θ))≤majoranaRotationReturn y φ ∧
      Real.exp (-4)*L≤q*Real.sin φ^2 ∧ q*Real.sin φ^2≤2*L := by
  let P:=q*Real.sin θ^2
  let h:=smallAngleDecay θ
  let A:=Real.log (P/L)
  have hP':0<P:=hL.trans_le hP
  have hq:0≤q:=nonneg_of_mul_nonneg_left hP'.le (by
    exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])))
  have hA:0≤A:=Real.log_nonneg ((le_div_iff₀ hL).2 (by simpa using hP))
  have hh:=smallAngleDecay_bounds θ hθ hθπ
  have hh1:h≤1:=hh.2.trans (by have :=Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ)); norm_num at this; exact this)
  obtain ⟨m,hm,hm₁,hm₂,S,hS,hcard,hj⟩:=smallAngle_indices A h hA hh.1 hh1
  have hne:S.Nonempty:=by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty.mp hno] at hcard
    norm_num at hcard
  let f:=fun j=>majoranaRotationReturn y (smallAngleAt θ j)
  have hf:∀j,0<f j ∧ f j≤1:=by
    intro j
    have hr:=smallAngleAt_range θ hθ hθπ j
    exact ⟨majoranaRotationReturn_pos y hy hn _ hr.1 hr.2,majoranaRotationReturn_le_one y hn _⟩
  have hu:0<majoranaRotationReturn y θ:=majoranaRotationReturn_pos y hy hn θ hθ.le (by linarith [Real.pi_pos])
  have hp:majoranaRotationReturn y θ≤1:=majoranaRotationReturn_le_one y hn θ
  have hp' : majoranaRotationReturn y θ^(4*m)≤∏ j∈Finset.range m,f j:=majorana_repeated_compression y hy hn θ hθ hθπ m hm
  obtain ⟨j,hjS,hjlog⟩:=smallAngle_product_find _ f m S hu hp hf hp' hS hne
  have hcardp:0<(S.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hne
  have hratio:((4*m:ℕ):ℝ)/(S.card:ℝ)≤2*(A+6):=by
    apply (div_le_iff₀ hcardp).mpr
    apply le_of_mul_le_mul_right _ hh.1
    push_cast
    have he:=mul_le_mul_of_nonneg_left hcard (show 0≤A+6 by linarith)
    nlinarith [hm₁,he]
  have hlog:Real.log (majoranaRotationReturn y θ)≤0:=Real.log_nonpos hu.le hp
  have hlow:= (mul_le_mul_of_nonpos_right hratio hlog).trans hjlog
  have hret:=Real.exp_le_exp.mpr hlow
  rw [Real.exp_log (hf j).1] at hret
  have hwin:=smallAngle_window_exp P L h hL hP j (hj j hjS).1 (hj j hjS).2
  have hsin:=smallAngleAt_window q hq θ hθ hθπ j
  have hr:=smallAngleAt_range θ hθ hθπ j
  refine ⟨smallAngleAt θ j,hr.1,hr.2,hret,hwin.1.trans hsin.1,?_⟩
  exact hsin.2.trans (mul_le_mul_of_nonneg_left hwin.2 (by norm_num))

end YangEvenCuts
