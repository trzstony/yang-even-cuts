import YangEvenCuts.OneBodyWeightedSlot
import YangEvenCuts.HessianGap
import YangEvenCuts.HodgeRotation

namespace YangEvenCuts
open scoped InnerProductSpace BigOperators

theorem hodge_involutive_even {d k l:ℕ} (h:k+l=d) (hk:Even k) (x:Form d k) :
    hodge (by omega : l+k=d) (hodge h x)=x := by
  funext I
  let J:=detComplement h I
  have hI:detComplement (by omega : l+k=d) J=I:=Subtype.ext (compl_compl I.val)
  rw [← hI,hodge_at_complement,hodge_at_complement]
  rw [hI,star_mul,star_star,star_shuffleSign,shuffleSign_swap J.val I.val (complement_disjoint h I).symm]
  rw [I.property,J.property]
  have he:Even (l*k):=hk.mul_left l
  rw [he.neg_one_pow,one_mul]
  change shuffleSign I.val J.val*(x I*shuffleSign I.val J.val)=x I
  calc
    _ = (shuffleSign I.val J.val*shuffleSign I.val J.val)*x I:=by ring
    _ = _ :=by rw [shuffleSign_sq,one_mul]

noncomputable local instance realHodgeHilbert (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal

theorem maximizing_pair_hodge {r s t:ℕ}
    (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s))
    (z:HilbertForm (2*(r+s+t)) (2*t)) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=
      (maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ)) :
    wedge (WithLp.ofLp x) (WithLp.ofLp y)=
      (maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ) • hodge (by omega : 2*t+(2*r+2*s)=2*(r+s+t)) (WithLp.ofLp z) := by
  let d:=2*(r+s+t)
  let M:=maxVolume d (2*r) (2*s) (2*t)
  let w:=wedge (WithLp.ofLp x) (WithLp.ofLp y)
  have hd:2*r+2*s+2*t=d:=by unfold d; omega
  let W:HilbertForm d (2*t):=WithLp.toLp 2 (hodge hd w)
  have hM:=maxVolume_pos r s t
  have hbound:‖W‖^2≤M^2:=by
    obtain ⟨v,hv,hval⟩:=(top_wedge_variational hd w).2
    let v':HilbertForm d (2*t):=WithLp.toLp 2 v
    have hunit:‖v'‖=1:=by
      have hh:=hilbertForm_normSq v'
      change ‖v'‖^2=normSq v at hh
      rw [hv] at hh
      nlinarith [norm_nonneg v']
    have hh:=maxVolume_upper (by omega : 2*r≤d) (by omega : 2*s≤d) (by omega : 2*t≤d) x y v' hx hy hunit
    have hnorm:‖fullVolume (gradeEmbed (WithLp.ofLp x)) (gradeEmbed (WithLp.ofLp y)) (gradeEmbed v)‖≤M:=hh
    rw [fullVolume_grade hd] at hnorm
    change ‖topCoefficient (regrade hd (wedge w v))‖≤M at hnorm
    have hh:=pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [hval] at hh
    rw [hilbertForm_normSq]
    change normSq (hodge hd w)≤M^2
    rw [hodge_normSq]
    exact hh
  have hinner:⟪W,z⟫_ℝ=M:=by
    change (Inner.inner ℂ W z).re=M
    have h:Inner.inner ℂ W z=inner (hodge hd w) (WithLp.ofLp z):=by
      rw [PiLp.inner_apply,inner]; apply Finset.sum_congr rfl; intro I _; simp [RCLike.inner_apply,W,Complex.star_def]; ring
    rw [h,← top_wedge_eq_inner_hodge hd]
    change (volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=M
    rw [he,Complex.ofReal_re]
  have hrem:=real_orthogonal_remainder_norm z W hz
  rw [real_inner_comm W z,hinner] at hrem
  have hzero:‖W-M • z‖^2=0:=le_antisymm (by linarith) (sq_nonneg _)
  have hEq:W=M • z:=sub_eq_zero.mp (norm_eq_zero.mp ((by nlinarith only [hzero,norm_nonneg (W-M • z)])))
  have hform:hodge hd w=(M:ℂ) • WithLp.ofLp z:=by
    funext I
    have hh:=congrArg (fun v:HilbertForm d (2*t)=>v I) hEq
    exact hh
  have hH:=congrArg (hodge (by omega : 2*t+(2*r+2*s)=d)) hform
  rw [hodge_involutive_even hd ((even_two_mul r).add (even_two_mul s))] at hH
  change w=(M:ℂ) • _ 
  rw [hH]
  funext I
  rw [show ((M:ℂ) • WithLp.ofLp z)=(fun I=>(M:ℂ)*WithLp.ofLp z I) by rfl,hodge_antilinear]
  simp [Pi.smul_apply,smul_eq_mul,Complex.star_def]

end YangEvenCuts
