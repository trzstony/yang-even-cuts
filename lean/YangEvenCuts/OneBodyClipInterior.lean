import YangEvenCuts.OneBodyExtendedTaylor

namespace YangEvenCuts

theorem oneBodyZ_strictAnti (γ w₀:ℝ) (hγ:0<γ) (hw₀:0<w₀) :
    StrictAnti (oneBodyZ γ w₀) := by
  intro s t hst
  unfold oneBodyZ oneBodyW
  apply div_lt_div_of_pos_right _ (by positivity)
  have hh:=mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith : 4*s<4*t)) hw₀
  linarith

theorem oneBodyClip_interior (γ w₀ θ lam:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hw₀:0<w₀)
    (hz0:0<oneBodyZ γ w₀ 0) (hzγ:oneBodyZ γ w₀ 0<γ)
    (hlam:0<lam) (hlam1:lam<1) :
    0<oneBodyZ γ w₀ (lam*oneBodyClip γ w₀ θ) ∧ oneBodyZ γ w₀ (lam*oneBodyClip γ w₀ θ)<γ := by
  let U:=oneBodyUpper γ w₀
  let L:=oneBodyLower γ w₀
  let C:=oneBodyClip γ w₀ θ
  have hU:0<U:=oneBodyUpper_pos γ w₀ hw₀ hz0 hγ
  have hL:γ<1→L<0:=oneBodyLower_neg γ w₀ hw₀ hzγ hγ
  have hCU:C≤U:=by
    unfold C oneBodyClip
    split_ifs with hlt
    · exact max_le ((hL hlt).le.trans hU.le) (min_le_right _ _)
    · exact min_le_right _ _
  have hClt:lam*C<U:=by
    have hmul:=mul_le_mul_of_nonneg_left hCU hlam.le
    exact hmul.trans_lt (by nlinarith only [mul_pos (sub_pos.mpr hlam1) hU])
  have hm:=oneBodyZ_strictAnti γ w₀ hγ hw₀
  have hpos:=hm hClt
  rw [oneBodyZ_upper γ w₀ hγ hw₀] at hpos
  refine ⟨hpos,?_⟩
  by_cases hlt:γ<1
  · have hCL:L≤C:=by unfold C oneBodyClip; rw [if_pos hlt]; exact le_max_left _ _
    have hh:L<lam*C:=by
      have hmul:=mul_le_mul_of_nonneg_left hCL hlam.le
      exact (show L<lam*L by nlinarith only [mul_pos (sub_pos.mpr hlam1) (neg_pos.mpr (hL hlt))]).trans_le hmul
    have hl:=hm hh
    rw [oneBodyZ_lower γ w₀ hγ hlt hw₀] at hl
    exact hl
  · have he:γ=1:=le_antisymm hγ1 (le_of_not_gt hlt)
    have hW:0<oneBodyW w₀ (lam*C):=mul_pos hw₀ (Real.exp_pos _)
    change (1+γ^2-oneBodyW w₀ (lam*C))/(2*γ)<γ
    rw [he]
    norm_num
    linarith

theorem oneBodyClip_range (γ w₀ θ:ℝ) (hγ:0<γ) (hw₀:0<w₀)
    (hz0:0<oneBodyZ γ w₀ 0) (hzγ:oneBodyZ γ w₀ 0<γ) :
    max (θ-oneBodyClip γ w₀ θ) 0=max (θ-oneBodyUpper γ w₀) 0 := by
  have hU:=oneBodyUpper_pos γ w₀ hw₀ hz0 hγ
  unfold oneBodyClip
  by_cases hlt:γ<1
  · rw [if_pos hlt]
    have hL:=oneBodyLower_neg γ w₀ hw₀ hzγ hγ hlt
    by_cases hθ:θ≤oneBodyUpper γ w₀
    · rw [min_eq_left hθ,max_eq_right (sub_nonpos.mpr hθ),max_eq_right (sub_nonpos.mpr (le_max_right _ _))]
    · have hh:oneBodyUpper γ w₀≤θ:=le_of_not_ge hθ
      rw [min_eq_right hh,max_eq_right (hL.le.trans hU.le)]
  · rw [if_neg hlt]
    by_cases hθ:θ≤oneBodyUpper γ w₀
    · rw [min_eq_left hθ,sub_self,max_self,max_eq_right (sub_nonpos.mpr hθ)]
    · rw [min_eq_right (le_of_not_ge hθ)]

end YangEvenCuts
