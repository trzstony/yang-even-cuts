import YangEvenCuts.PerturbedEigenline
namespace YangEvenCuts
open scoped InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A self-adjoint reference with simple top eigenvalue one and gap 1/2
has minimum singular value ≥1/4 on the paper's circular contour. -/
theorem contour_reference_lower (S:EndOp E) (ξ:E)
    (hξ:‖ξ‖=1) (hS:S.IsSymmetric) (htop:S ξ=ξ)
    (hgap:∀ x:E, Inner.inner ℂ ξ x=0 → (Inner.inner ℂ x (S x)).re≤‖x‖^2/2)
    (z:ℂ) (hz:‖z-1‖=1/4) (v:E):
    ‖v‖/4≤‖(z • (1:EndOp E)-S) v‖:=by
  let c:=Inner.inner ℂ ξ v
  let w:=v-c • ξ
  let R:=z • (1:EndOp E)-S
  have hi:Inner.inner ℂ ξ ξ=1:=by rw [inner_self_eq_norm_sq_to_K,hξ]; norm_num
  have hw:Inner.inner ℂ ξ w=0:=by
    unfold w c
    rw [inner_sub_right,inner_smul_right,hi,mul_one,sub_self]
  have hSw:Inner.inner ℂ ξ (S w)=0:=by rw [←hS ξ w,htop,hw]
  have hRw:Inner.inner ℂ ξ (R w)=0:=by
    change Inner.inner ℂ ξ (z • w-S w)=0
    rw [inner_sub_right,inner_smul_right,hw,hSw,mul_zero,sub_zero]
  have hzr:3/4≤z.re:=by
    have H:=Complex.abs_re_le_norm (z-1)
    rw [hz,Complex.sub_re,Complex.one_re] at H
    linarith only [(abs_le.mp H).1]
  have hquad:‖w‖^2/4≤(Inner.inner ℂ w (R w)).re:=by
    change _≤(Inner.inner ℂ w (z • w-S w)).re
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,Complex.sub_re,Complex.mul_re]
    have Hr:((‖w‖:ℂ)^2).re=‖w‖^2:=by simp [pow_two,Complex.mul_re]
    have Hi:((‖w‖:ℂ)^2).im=0:=by simp [pow_two,Complex.mul_im]
    change ‖w‖^2/4≤z.re*((‖w‖:ℂ)^2).re-z.im*((‖w‖:ℂ)^2).im-_
    rw [Hr,Hi,mul_zero,sub_zero]
    exact (by nlinarith only [hgap w hw,mul_le_mul_of_nonneg_right hzr (sq_nonneg ‖w‖)])
  have hn:‖w‖/4≤‖R w‖:=by
    have H:=hquad.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) w (R w)))
    by_cases he:‖w‖=0
    · simp [he]
    · have hp:0<‖w‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
      apply le_of_mul_le_mul_left _ hp
      nlinarith only [H]
  have ev:v=c • ξ+w:=by unfold w; abel
  have hRξ:R (c • ξ)=((z-1)*c) • ξ:=by
    change z • (c • ξ)-S (c • ξ)=_
    rw [map_smul,htop,smul_smul,sub_mul,one_mul,sub_smul]
  have horth:Inner.inner ℂ (c • ξ) w=0:=by rw [inner_smul_left,hw,mul_zero]
  have horthR:Inner.inner ℂ (((z-1)*c) • ξ) (R w)=0:=by rw [inner_smul_left,hRw,mul_zero]
  have hnorm:‖v‖^2=‖c • ξ‖^2+‖w‖^2:=by
    conv_lhs=>rw [ev]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hnormR:‖R v‖^2=‖((z-1)*c) • ξ‖^2+‖R w‖^2:=by
    conv_lhs=>rw [ev,map_add,hRξ]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horthR
  rw [norm_smul,norm_mul,hz,hξ,mul_one] at hnormR
  rw [norm_smul,hξ,mul_one] at hnorm
  change ‖v‖/4≤‖R v‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have hsq:=pow_le_pow_left₀ (show 0≤‖w‖/4 by positivity) hn 2
  nlinarith only [hnorm,hnormR,hsq]

/-- The contour inverse exists and has norm at most eight under the
1/8 operator perturbation used in the paper. -/
theorem contour_perturbed_resolvent (S A:EndOp E) (ξ:E)
    (hξ:‖ξ‖=1) (hS:S.IsSymmetric) (htop:S ξ=ξ)
    (hgap:∀ x:E, Inner.inner ℂ ξ x=0 → (Inner.inner ℂ x (S x)).re≤‖x‖^2/2)
    (hp:∀ x:E, ‖(A-S) x‖≤‖x‖/8)
    (z:ℂ) (hz:‖z-1‖=1/4):
    ∃ R:EndOp E, R*(z • (1:EndOp E)-A)=1 ∧ (z • (1:EndOp E)-A)*R=1 ∧
      ∀ x:E, ‖R x‖≤8*‖x‖:=by
  let T:=z • (1:EndOp E)-A
  have H (v:E):‖v‖/8≤‖T v‖:=by
    have hh:=contour_reference_lower S ξ hξ hS htop hgap z hz v
    have he:(z • (1:EndOp E)-S) v=T v+(A-S) v:=by
      unfold T
      simp only [LinearMap.sub_apply]
      abel
    rw [he] at hh
    have htri:=norm_add_le (T v) ((A-S) v)
    linarith only [hh,htri,hp v]
  have hinj:Function.Injective T:=by
    intro x y h
    have hh:=H (x-y)
    rw [map_sub,h,sub_self,norm_zero] at hh
    have he:‖x-y‖=0:=by linarith [norm_nonneg (x-y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp he)
  let R:EndOp E:=(LinearEquiv.ofBijective T ⟨hinj,(LinearMap.injective_iff_surjective (f:=T)).mp hinj⟩).symm.toLinearMap
  have hRT:R*T=1:=by
    apply LinearMap.ext
    intro x
    exact LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective T ⟨hinj,(LinearMap.injective_iff_surjective (f:=T)).mp hinj⟩) x
  have hTR:T*R=1:=by
    apply LinearMap.ext
    intro x
    exact LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective T ⟨hinj,(LinearMap.injective_iff_surjective (f:=T)).mp hinj⟩) x
  refine ⟨R,hRT,hTR,?_⟩
  intro x
  have hh:=H (R x)
  rw [←mul_apply_eq_comp,hTR,one_apply_eq_self] at hh
  linarith

end YangEvenCuts
