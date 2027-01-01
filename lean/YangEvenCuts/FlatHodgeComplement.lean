import YangEvenCuts.PublicEndpointExact
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem flat_hodge_pairing_norm (r t:ℕ) (e:Frame (2*(r+t))):
    ‖inner (hodge (by omega:2*r+2*t=2*(r+t)) (Q (flatTwoForm e) r)) (Q (flatTwoForm e) t)‖^2=1:=by
  let n:=r+t
  have HF (j:ℕ):Q (flatTwoForm e) j=frameExteriorForm e (Q (coordinatePair n) j):=by
    apply gradeEmbed_injective
    rw [frameExteriorForm_embed,rigidityFrame_Q,←rigidityFrame_flat_coordinate]
  have Hnorm:normSq (wedge (Q (flatTwoForm e) r) (Q (flatTwoForm e) t))=1:=by
    rw [HF r,HF t,←frameExteriorForm_wedge,frameExteriorForm_normSq,Q_coordinatePair (by omega),Q_coordinatePair (by omega)]
    rw [←gradeEmbed_norm,←gradeEmbed_regrade (by omega:2*r+2*t=2*(r+t)),wedge_embedded,gradeEmbed_norm,embedPaired_normSq]
    change normSq (pairedMul (pairedConst n r _) (pairedConst n t _))=1
    rw [pairedMul_const_eq,normSq_pairedConst]
    have hchoose:n.choose t=n.choose r:=by
      rw [←Nat.choose_symm (show r≤n by omega),show n-r=t by omega]
    have hpos:0<(n.choose r:ℝ):=by exact_mod_cast Nat.choose_pos (show r≤n by omega)
    change (n.choose n:ℝ)*‖(n.choose r:ℂ)*((((Real.sqrt (n.choose r:ℝ))⁻¹:ℝ):ℂ)*(((Real.sqrt (n.choose t:ℝ))⁻¹:ℝ):ℂ))‖^2=1
    rw [hchoose,Nat.choose_self,Nat.cast_one,one_mul]
    have H:((n.choose r:ℂ)*(((Real.sqrt (n.choose r:ℝ))⁻¹:ℝ):ℂ)*(((Real.sqrt (n.choose r:ℝ))⁻¹:ℝ):ℂ))=1:=by
      rw [←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_mul]
      have Hr:(n.choose r:ℝ)*(Real.sqrt (n.choose r:ℝ))⁻¹*(Real.sqrt (n.choose r:ℝ))⁻¹=1:=by
        have hs:=Real.sq_sqrt hpos.le
        field_simp
        nlinarith
      rw [Hr,Complex.ofReal_one]
    rw [←mul_assoc,H,norm_one,one_pow]
  rw [←top_wedge_eq_inner_hodge]
  have Htop {d:ℕ} (x:Form d d):‖topCoefficient x‖^2=normSq x:=by
    classical
    have hcard:Fintype.card (DetIndex d d)=1:=by rw [detIndex_card,Nat.choose_self]
    let :Unique (DetIndex d d):=Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp hcard)
    unfold topCoefficient normSq
    simp
  rw [Htop,←gradeEmbed_norm,gradeEmbed_regrade,gradeEmbed_norm]
  exact Hnorm

theorem flat_hodge_complement (r t:ℕ) (e:Frame (2*(r+t))):
    ∃ ζ:ℂ,‖ζ‖=1 ∧
    hodge (by omega:2*r+2*t=2*(r+t)) (Q (flatTwoForm e) r)=ζ • Q (flatTwoForm e) t:=by
  let u:HilbertForm (2*(r+t)) (2*t):=WithLp.toLp 2 (hodge (by omega:2*r+2*t=2*(r+t)) (Q (flatTwoForm e) r))
  let v:HilbertForm (2*(r+t)) (2*t):=WithLp.toLp 2 (Q (flatTwoForm e) t)
  have hu:‖u‖=1:=by
    have H:=hilbertForm_normSq u
    change ‖u‖^2=normSq (hodge _ (Q (flatTwoForm e) r)) at H
    rw [hodge_normSq,show normSq (Q (flatTwoForm e) r)=1 from rigidityFlatUnit e r (by omega)] at H
    nlinarith [norm_nonneg u]
  have hv:‖v‖=1:=by
    have H:=hilbertForm_normSq v
    change ‖v‖^2=normSq (Q (flatTwoForm e) t) at H
    rw [show normSq (Q (flatTwoForm e) t)=1 from rigidityFlatUnit e t (by omega)] at H
    nlinarith [norm_nonneg v]
  have H:‖⟪u,v⟫_ℂ‖^2=1:=by
    have he:⟪u,v⟫_ℂ=inner (WithLp.ofLp u) (WithLp.ofLp v):=by
      rw [PiLp.inner_apply,inner]
      apply Finset.sum_congr rfl
      intro I _
      simp [RCLike.inner_apply,mul_comm]
    rw [he]
    exact flat_hodge_pairing_norm r t e
  let ζ:=⟪v,u⟫_ℂ
  have hζ:‖ζ‖=1:=by
    unfold ζ
    rw [←inner_conj_symm]
    change ‖star ⟪u,v⟫_ℂ‖=1
    rw [norm_star]
    nlinarith [norm_nonneg ⟪u,v⟫_ℂ]
  have horth:⟪v,u-ζ • v⟫_ℂ=0:=by
    unfold ζ
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hv]
    norm_num
  have he:u=ζ • v+(u-ζ • v):=by abel
  have horth':⟪ζ • v,u-ζ • v⟫_ℂ=0:=by rw [inner_smul_left,horth,mul_zero]
  have Hn:‖u‖^2=‖ζ • v‖^2+‖u-ζ • v‖^2:=by
    conv_lhs=>rw [he]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth'
  rw [hu,norm_smul,hζ,hv,mul_one] at Hn
  have hzero:‖u-ζ • v‖=0:=by nlinarith [norm_nonneg (u-ζ • v)]
  have hE:u=ζ • v:=sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact ⟨ζ,hζ,congrArg WithLp.ofLp hE⟩

end YangEvenCuts
