import YangEvenCuts.BandAdjoint
import YangEvenCuts.QuadraticRankOne

/-! A direct rank-one perturbation argument replacing contour integration.
The manuscript's self-adjoint gap and 1/8 norm perturbation imply the
same bound 2 on the conjugated rank-one projection. -/
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem orthogonal_eigen_remainder_bound (S A:EndOp E) (ξ v:E)
    (hξ:‖ξ‖=1) (hS:S.IsSymmetric) (htop:S ξ=ξ)
    (hgap:∀ x:E, Inner.inner ℂ ξ x=0 → (Inner.inner ℂ x (S x)).re≤‖x‖^2/2)
    (ε:ℝ) (hε:0≤ε) (hpert:∀ x:E, ‖(A-S) x‖≤ε*‖x‖)
    (hv:A v=v) :
    ‖v-(Inner.inner ℂ ξ v) • ξ‖≤2*ε*‖v‖ := by
  let c := Inner.inner ℂ ξ v
  let w := v-c • ξ
  have hi : Inner.inner ℂ ξ ξ=1 := by rw [inner_self_eq_norm_sq_to_K,hξ]; norm_num
  have hw : Inner.inner ℂ ξ w=0 := by
    unfold w c
    rw [inner_sub_right,inner_smul_right,hi,mul_one,sub_self]
  have hgap' := hgap w hw
  have hcomp : w-S w=(A-S) v := by
    dsimp [w]
    rw [map_sub,map_smul,htop,hv]
    abel
  have hquad : ‖w‖^2/2≤(Inner.inner ℂ w (w-S w)).re := by
    rw [inner_sub_right,Complex.sub_re]
    have hh : (Inner.inner ℂ w w).re=‖w‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
    rw [hh]
    linarith
  have hn := (Complex.re_le_norm (Inner.inner ℂ w (w-S w))).trans (norm_inner_le_norm (𝕜:=ℂ) w (w-S w))
  rw [hcomp] at hn hquad
  have hprod := hquad.trans (hn.trans (mul_le_mul_of_nonneg_left (hpert v) (norm_nonneg w)))
  by_cases hzero:‖w‖=0
  · change ‖w‖≤_
    rw [hzero]; positivity
  · have hpos : 0<‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    change ‖w‖≤_
    apply le_of_mul_le_mul_right _ hpos
    nlinarith only [hprod]

theorem rank_one_projection_product_bound (ξ v w:E)
    (hξ:‖ξ‖=1) (hpair:Inner.inner ℂ w v=1)
    (hv:‖v-(Inner.inner ℂ ξ v) • ξ‖≤‖v‖/4)
    (hw:‖w-(Inner.inner ℂ ξ w) • ξ‖≤‖w‖/4) :
    ‖v‖*‖w‖≤2 := by
  let c := Inner.inner ℂ ξ v
  let d := Inner.inner ℂ ξ w
  let a := v-c • ξ
  let b := w-d • ξ
  have hi : Inner.inner ℂ ξ ξ=1 := by rw [inner_self_eq_norm_sq_to_K,hξ]; norm_num
  have ha : Inner.inner ℂ ξ a=0 := by dsimp [a,c]; rw [inner_sub_right,inner_smul_right,hi,mul_one,sub_self]
  have hb : Inner.inner ℂ ξ b=0 := by dsimp [b,d]; rw [inner_sub_right,inner_smul_right,hi,mul_one,sub_self]
  have ha' : Inner.inner ℂ a ξ=0 := by rw [← inner_conj_symm,ha,map_zero]
  have hb' : Inner.inner ℂ b ξ=0 := by rw [← inner_conj_symm,hb,map_zero]
  have ev : v=c • ξ+a := by dsimp [a]; abel
  have ew : w=d • ξ+b := by dsimp [b]; abel
  have hc : (3/4:ℝ)*‖v‖≤‖c‖ := by
    have h : ‖v‖≤‖c‖+‖a‖ := by
      conv_lhs => rw [ev]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul,hξ,mul_one])
    change ‖a‖≤‖v‖/4 at hv
    linarith
  have hd : (3/4:ℝ)*‖w‖≤‖d‖ := by
    have h : ‖w‖≤‖d‖+‖b‖ := by
      conv_lhs => rw [ew]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul,hξ,mul_one])
    change ‖b‖≤‖w‖/4 at hw
    linarith
  have hpair' : star d*c+Inner.inner ℂ b a=1 := by
    have hh := hpair
    rw [ew,ev,inner_add_left,inner_add_right,inner_add_right,inner_smul_left,inner_smul_right,
      hi,mul_one,inner_smul_left,ha,mul_zero,inner_smul_right,hb',mul_zero,add_zero,zero_add] at hh
    exact hh
  have hcprod : (9/16:ℝ)*(‖v‖*‖w‖)≤‖d‖*‖c‖ := by
    have h := mul_le_mul hd hc (by positivity) (norm_nonneg _)
    nlinarith only [h]
  have hab : ‖Inner.inner ℂ b a‖≤‖v‖*‖w‖/16 := by
    have hh := norm_inner_le_norm (𝕜:=ℂ) b a
    change ‖b‖≤‖w‖/4 at hw
    change ‖a‖≤‖v‖/4 at hv
    exact hh.trans (by nlinarith only [mul_le_mul hw hv (norm_nonneg _) (by positivity : 0≤‖w‖/4)])
  have hh : ‖d‖*‖c‖≤1+‖Inner.inner ℂ b a‖ := by
    have he : star d*c=1-Inner.inner ℂ b a := by rw [← hpair']; ring
    rw [← norm_star d,← norm_mul,he]
    simpa using norm_sub_le (1:ℂ) (Inner.inner ℂ b a)
  linarith

/-- A conjugated top eigenline has bounded rank-one norm, using both
right and left eigenvectors and the symmetric reference gap. -/
theorem perturbed_top_projection (S A:EndOp E) (ξ v w:E)
    (hξ:‖ξ‖=1) (hS:S.IsSymmetric) (htop:S ξ=ξ)
    (hgap:∀ x:E, Inner.inner ℂ ξ x=0 → (Inner.inner ℂ x (S x)).re≤‖x‖^2/2)
    (hp:∀ x:E, ‖(A-S) x‖≤‖x‖/8)
    (hv:A v=v) (hw:star A w=w) (hpair:Inner.inner ℂ w v=1) :
    ‖v‖*‖w‖≤2 := by
  have hSA : star S=S := by
    rw [LinearMap.star_eq_adjoint,LinearMap.IsSymmetric.adjoint_eq hS]
  have hpert' (x:E) : ‖(star A-S) x‖≤‖x‖/8 := by
    have he : star (star A-S)=A-S := by simp [star_sub,hSA]
    have hh := adjoint_bound_transfer (star A-S) (1/8) (by norm_num) (fun x => by
      rw [← LinearMap.star_eq_adjoint,he]; simpa [div_eq_mul_inv,mul_comm] using hp x) x
    linarith
  have h₁ := orthogonal_eigen_remainder_bound S A ξ v hξ hS htop hgap (1/8) (by norm_num)
    (fun x => by simpa [div_eq_mul_inv,mul_comm] using hp x) hv
  have h₂ := orthogonal_eigen_remainder_bound S (star A) ξ w hξ hS htop hgap (1/8) (by norm_num)
    (fun x => by simpa [div_eq_mul_inv,mul_comm] using hpert' x) hw
  exact rank_one_projection_product_bound ξ v w hξ hpair (by linarith) (by linarith)

end
end YangEvenCuts
