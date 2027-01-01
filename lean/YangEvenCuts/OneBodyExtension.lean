import YangEvenCuts.OneBodyStart

namespace YangEvenCuts
open Set

theorem oneBodySlope_monotone_difference (γ w₀ α β:ℝ)
    (hγ0:0<γ) (hγ1:γ≤1) (hw₀:0<w₀) (hab:α≤β)
    (hz:∀ t∈Set.Icc α β,0≤oneBodyZ γ w₀ t ∧ oneBodyZ γ w₀ t≤γ ∧ oneBodyZ γ w₀ t<1) :
    oneBodyLprime γ w₀ β-oneBodyLprime γ w₀ α≤32/γ^2*(β-α) := by
  let F:=fun t:ℝ=>32/γ^2*t-oneBodyLprime γ w₀ t
  have hF (t:ℝ) (ht:t∈Set.Icc α β) : HasDerivAt F (32/γ^2-oneBodyLsecond γ w₀ t) t := by
    have hz' := hz t ht
    have hza:|oneBodyZ γ w₀ t|<1:=by rw [abs_of_nonneg hz'.1]; exact hz'.2.2
    convert ((hasDerivAt_id t).const_mul (32/γ^2)).sub
      (oneBodyLprime_deriv γ w₀ t hγ0.ne' hza) using 1
    · funext s; rfl
    · ring
  have hm : MonotoneOn F (Set.Icc α β) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht; exact (hF t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hF t (interior_subset ht)).deriv]
      exact sub_nonneg.mpr (oneBodyLsecond_bound γ w₀ t hγ0 hγ1
        (hz t (interior_subset ht)).1 (hz t (interior_subset ht)).2.1 (hz t (interior_subset ht)).2.2)
  have H := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp [F] at H
  linarith

theorem oneBodyZ_antitone (γ w₀:ℝ) (hγ:0<γ) (hw₀:0<w₀) :
    Antitone (oneBodyZ γ w₀) := by
  intro s t hst
  unfold oneBodyZ oneBodyW
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : 4*s≤4*t)) hw₀.le
  linarith

noncomputable def oneBodyUpper (γ w₀:ℝ) := Real.log ((1+γ^2)/w₀)/4
noncomputable def oneBodyLower (γ w₀:ℝ) := Real.log ((1-γ^2)/w₀)/4

theorem oneBodyZ_upper (γ w₀:ℝ) (hγ:0<γ) (hw₀:0<w₀) :
    oneBodyZ γ w₀ (oneBodyUpper γ w₀)=0 := by
  unfold oneBodyUpper oneBodyZ oneBodyW
  rw [show 4*(Real.log ((1+γ^2)/w₀)/4)=Real.log ((1+γ^2)/w₀) by ring,
    Real.exp_log (by positivity)]
  field_simp
  ring

theorem oneBodyZ_lower (γ w₀:ℝ) (hγ:0<γ) (hγ1:γ<1) (hw₀:0<w₀) :
    oneBodyZ γ w₀ (oneBodyLower γ w₀)=γ := by
  have hp:0<1-γ^2:=by nlinarith [mul_pos (show 0<1-γ by linarith) (show 0<1+γ by linarith)]
  unfold oneBodyLower oneBodyZ oneBodyW
  rw [show 4*(Real.log ((1-γ^2)/w₀)/4)=Real.log ((1-γ^2)/w₀) by ring,
    Real.exp_log (by positivity)]
  field_simp
  ring

theorem oneBodyLprime_upper (γ w₀:ℝ) (hγ:0<γ) (hw₀:0<w₀) :
    oneBodyLprime γ w₀ (oneBodyUpper γ w₀)=2 := by
  unfold oneBodyLprime
  rw [oneBodyZ_upper γ w₀ hγ hw₀]
  simp

theorem oneBodyLprime_lower (γ w₀:ℝ) (hγ:0<γ) (hγ1:γ<1) (hw₀:0<w₀) :
    oneBodyLprime γ w₀ (oneBodyLower γ w₀)=0 := by
  have hp:0<1-γ^2:=by nlinarith [mul_pos (show 0<1-γ by linarith) (show 0<1+γ by linarith)]
  unfold oneBodyLprime
  rw [oneBodyW_eq_z γ w₀ _ hγ.ne',oneBodyZ_lower γ w₀ hγ hγ1 hw₀]
  field_simp [hγ.ne',hp.ne']
  ring

theorem oneBodyUpper_pos (γ w₀:ℝ) (hw₀:0<w₀) (hz:0<oneBodyZ γ w₀ 0) (hγ:0<γ) :
    0<oneBodyUpper γ w₀ := by
  have h := oneBodyW_eq_z γ w₀ 0 hγ.ne'
  simp only [oneBodyW,mul_zero,Real.exp_zero,mul_one] at h
  unfold oneBodyUpper
  have hlt : 1<(1+γ^2)/w₀ := (one_lt_div hw₀).mpr (by nlinarith [mul_pos hγ hz])
  exact div_pos (Real.log_pos hlt) (by norm_num)

theorem oneBodyLower_neg (γ w₀:ℝ) (hw₀:0<w₀) (hz:oneBodyZ γ w₀ 0<γ) (hγ:0<γ) (hγ1:γ<1) :
    oneBodyLower γ w₀<0 := by
  have h := oneBodyW_eq_z γ w₀ 0 hγ.ne'
  simp only [oneBodyW,mul_zero,Real.exp_zero,mul_one] at h
  unfold oneBodyLower
  have hlt : (1-γ^2)/w₀<1 := (div_lt_one hw₀).mpr (by nlinarith [mul_pos hγ (sub_pos.mpr hz)])
  have hp:0<1-γ^2:=by nlinarith [mul_pos (show 0<1-γ by linarith) (show 0<1+γ by linarith)]
  exact div_neg_of_neg_of_pos (Real.log_neg (by positivity) hlt) (by norm_num)

noncomputable def oneBodyClip (γ w₀ θ:ℝ) : ℝ :=
  if γ<1 then max (oneBodyLower γ w₀) (min θ (oneBodyUpper γ w₀))
  else min θ (oneBodyUpper γ w₀)

noncomputable def oneBodyExtendedL (γ w₀ θ:ℝ) : ℝ :=
  oneBodyL γ w₀ (oneBodyClip γ w₀ θ)+2*max (θ-oneBodyUpper γ w₀) 0

end YangEvenCuts
