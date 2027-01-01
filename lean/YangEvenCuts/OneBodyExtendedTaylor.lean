import YangEvenCuts.OneBodyExtension

namespace YangEvenCuts
open Set

theorem oneBody_valid_range (γ w₀ t:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hw₀:0<w₀)
    (htU:t≤oneBodyUpper γ w₀) (htL:γ<1 → oneBodyLower γ w₀≤t) :
    0≤oneBodyZ γ w₀ t ∧ oneBodyZ γ w₀ t≤γ ∧ oneBodyZ γ w₀ t<1 := by
  have hmono := oneBodyZ_antitone γ w₀ hγ hw₀
  have hz0:=hmono htU
  rw [oneBodyZ_upper γ w₀ hγ hw₀] at hz0
  by_cases hlt:γ<1
  · have hzγ:=hmono (htL hlt)
    rw [oneBodyZ_lower γ w₀ hγ hlt hw₀] at hzγ
    exact ⟨hz0,hzγ,hzγ.trans_lt hlt⟩
  · have he:γ=1:=le_antisymm hγ1 (le_of_not_gt hlt)
    have hW:0<oneBodyW w₀ t:=mul_pos hw₀ (Real.exp_pos _)
    have hz1:oneBodyZ γ w₀ t<1:=by unfold oneBodyZ; rw [he]; linarith
    exact ⟨hz0,by simpa [he] using hz1.le,hz1⟩

theorem oneBody_valid_interval (γ w₀ θ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hw₀:0<w₀)
    (hz0:0<oneBodyZ γ w₀ 0) (hzγ:oneBodyZ γ w₀ 0<γ)
    (hθU:θ≤oneBodyUpper γ w₀) (hθL:γ<1 → oneBodyLower γ w₀≤θ) :
    ∀ t∈Set.uIcc 0 θ,0≤oneBodyZ γ w₀ t ∧ oneBodyZ γ w₀ t≤γ ∧ oneBodyZ γ w₀ t<1 := by
  have hU:=oneBodyUpper_pos γ w₀ hw₀ hz0 hγ
  intro t ht
  apply oneBody_valid_range γ w₀ t hγ hγ1 hw₀
  · exact ht.2.trans (max_le hU.le hθU)
  · intro hlt
    exact (le_min (oneBodyLower_neg γ w₀ hw₀ hzγ hγ hlt).le (hθL hlt)).trans ht.1

theorem oneBodyExtendedTaylor_upper (γ w₀ θ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hw₀:0<w₀)
    (hz0:0<oneBodyZ γ w₀ 0) (hzγ:oneBodyZ γ w₀ 0<γ) :
    oneBodyExtendedL γ w₀ θ≤oneBodyL γ w₀ 0+oneBodyLprime γ w₀ 0*θ+16/γ^2*θ^2 := by
  let U:=oneBodyUpper γ w₀
  let L:=oneBodyLower γ w₀
  let Q := fun θ => oneBodyL γ w₀ 0+oneBodyLprime γ w₀ 0*θ+16/γ^2*θ^2
  have hU:0<U:=oneBodyUpper_pos γ w₀ hw₀ hz0 hγ
  have hL:γ<1 → L<0:=oneBodyLower_neg γ w₀ hw₀ hzγ hγ
  have hTaylor (t:ℝ) (htU:t≤U) (htL:γ<1 → L≤t) :
      oneBodyL γ w₀ t≤Q t :=
    oneBodyTaylor_upper γ w₀ t hγ hγ1 hw₀ (oneBody_valid_interval γ w₀ t hγ hγ1 hw₀ hz0 hzγ htU htL)
  have hUp:2≤oneBodyLprime γ w₀ 0+32/γ^2*U:=by
    have H:=oneBodySlope_monotone_difference γ w₀ 0 U hγ hγ1 hw₀ hU.le
      (by
        intro t ht
        apply oneBody_valid_range γ w₀ t hγ hγ1 hw₀ ht.2
        intro hlt
        exact (hL hlt).le.trans ht.1)
    rw [oneBodyLprime_upper γ w₀ hγ hw₀,sub_zero] at H
    linarith
  have hLow (hlt:γ<1) : oneBodyLprime γ w₀ 0+32/γ^2*L≤0 := by
    have H:=oneBodySlope_monotone_difference γ w₀ L 0 hγ hγ1 hw₀ (hL hlt).le
      (by
        intro t ht
        apply oneBody_valid_range γ w₀ t hγ hγ1 hw₀ (ht.2.trans hU.le)
        intro _; exact ht.1)
    rw [oneBodyLprime_lower γ w₀ hγ hlt hw₀,sub_zero,zero_sub] at H
    linarith
  by_cases hθ:U≤θ
  · have hclip:oneBodyClip γ w₀ θ=U:=by
      unfold oneBodyClip
      rw [min_eq_right hθ]
      split_ifs with hlt
      · exact max_eq_right ((hL hlt).le.trans hU.le)
      · rfl
    unfold oneBodyExtendedL
    rw [hclip,max_eq_left (sub_nonneg.mpr hθ)]
    have hT:=hTaylor U le_rfl (fun hlt=>(hL hlt).le.trans hU.le)
    have hq : Q U+2*(θ-U)≤Q θ := by
      have hpos:=mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr hUp)
      have hsq:=mul_nonneg (show 0≤16/γ^2 by positivity) (sq_nonneg (θ-U))
      have he : Q θ-(Q U+2*(θ-U))=(θ-U)*(oneBodyLprime γ w₀ 0+32/γ^2*U-2)+16/γ^2*(θ-U)^2 := by unfold Q; ring
      linarith only [he,hpos,hsq]
    change oneBodyL γ w₀ U+2*(θ-U)≤Q θ
    exact le_trans (by gcongr) hq
  · have hθU:θ≤U:=le_of_not_ge hθ
    by_cases hlt:γ<1
    · by_cases hθL: L≤θ
      · unfold oneBodyExtendedL oneBodyClip
        rw [if_pos hlt,min_eq_left hθU,max_eq_right hθL,max_eq_right (sub_nonpos.mpr hθU),mul_zero,add_zero]
        exact hTaylor θ hθU (fun _=>hθL)
      · have hθL':θ≤L:=le_of_not_ge hθL
        unfold oneBodyExtendedL oneBodyClip
        rw [if_pos hlt,min_eq_left hθU,max_eq_left hθL',max_eq_right (sub_nonpos.mpr hθU),mul_zero,add_zero]
        have hT:=hTaylor L ((hL hlt).le.trans hU.le) (fun _=>le_rfl)
        have hq:Q L≤Q θ:=by
          have hpos:=mul_nonneg (sub_nonneg.mpr hθL') (neg_nonneg.mpr (hLow hlt))
          have hsq:=mul_nonneg (show 0≤16/γ^2 by positivity) (sq_nonneg (θ-L))
          have he : Q θ-Q L=(L-θ)*(-(oneBodyLprime γ w₀ 0+32/γ^2*L))+16/γ^2*(θ-L)^2 := by unfold Q; ring
          linarith only [he,hpos,hsq]
        exact hT.trans hq
    · unfold oneBodyExtendedL oneBodyClip
      rw [if_neg hlt,min_eq_left hθU,max_eq_right (sub_nonpos.mpr hθU),mul_zero,add_zero]
      exact hTaylor θ hθU (fun h=>False.elim (hlt h))

end YangEvenCuts
