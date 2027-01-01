import YangEvenCuts.InversePairStationarity
namespace YangEvenCuts
open scoped InnerProductSpace
set_option maxHeartbeats 450000
variable {d:ℕ}
local notation "F" => Reused.Fk (Fin d)
local notation "AOp" => EndOp F
noncomputable local instance inverseRealHilbert : InnerProductSpace ℝ F := InnerProductSpace.complexToReal

theorem inverseDamp_pair_rotation_formula (z:ℝ) (i j:Fin d) (ζ:ℂ) (θ:ℝ) (f:F):
    let C:=ζ • inversePairCreator i j
    inverseDamp z (inversePairRotation i j ζ θ f)=
      inverseDamp z f+(Real.cos θ-1) • inverseDamp z ((C*star C+star C*C) f)+
        Real.sin θ • inverseDamp z ((C-star C) f):=by
  dsimp only
  unfold inversePairRotation generalRotation inverseDamp
  simp only [LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,map_smul]
  rfl

attribute [local irreducible] inverseDamp inversePairRotation inversePairCreator in
set_option maxHeartbeats 1000000 in
theorem inversePair_damp_deriv (z:ℝ) (i j:Fin d) (ζ:ℂ) (f:F):
    let C:=ζ • inversePairCreator i j
    HasDerivAt (fun θ:ℝ=>inverseDamp z (inversePairRotation i j ζ θ f))
      (inverseDamp z ((C-star C) f)) 0:=by
  dsimp only
  let C:=ζ • inversePairCreator i j
  let T:=inverseDamp z f
  let P:=inverseDamp z ((C*star C+star C*C) f)
  let Q:=inverseDamp z ((C-star C) f)
  have he:(fun θ:ℝ=>inverseDamp z (inversePairRotation i j ζ θ f))=
    fun θ=>T+(Real.cos θ-1) • P+Real.sin θ • Q:=funext (fun θ=>inverseDamp_pair_rotation_formula z i j ζ θ f)
  rw [he]
  have h₁:=((Real.hasDerivAt_cos 0).sub_const 1).smul_const P
  have h₂:=(Real.hasDerivAt_sin 0).smul_const Q
  have h:HasDerivAt (fun θ:ℝ=>T+(Real.cos θ-1) • P+Real.sin θ • Q) (0+(-Real.sin 0) • P+(Real.cos 0) • Q) 0:=
    ((hasDerivAt_const 0 T).add h₁).add h₂
  change HasDerivAt _ Q 0
  simpa only [Real.sin_zero,neg_zero,zero_smul,add_zero,zero_add,Real.cos_zero,one_smul] using h

theorem inversePair_stationary_real (z:ℝ) (i j:Fin d) (ζ:ℂ) (f:F)
    (hmax:∀ θ:ℝ,‖inverseDamp z (inversePairRotation i j ζ θ f)‖^2≤‖inverseDamp z f‖^2):
    let C:=ζ • inversePairCreator i j
    (⟪inverseDamp z f,inverseDamp z ((C-star C) f)⟫_ℂ).re=0:=by
  dsimp only
  let C:=ζ • inversePairCreator i j
  let T:=inverseDamp z f
  let Q:=inverseDamp z ((C-star C) f)
  let Fθ:=fun θ:ℝ=>inverseDamp z (inversePairRotation i j ζ θ f)
  have h0:Fθ 0=T:=by unfold Fθ; rw [inverseDamp_pair_rotation_formula]; simp [T]
  have hd:HasDerivAt Fθ Q 0:=inversePair_damp_deriv z i j ζ f
  have hd2:=hd.norm_sq
  have hm:IsLocalMax (fun θ:ℝ=>‖Fθ θ‖^2) 0:=by
    apply Filter.Eventually.of_forall
    intro θ
    change ‖Fθ θ‖^2≤‖Fθ 0‖^2
    rw [h0]
    exact hmax θ
  have hz:=hm.hasDerivAt_eq_zero hd2
  rw [h0] at hz
  change (2:ℝ)*(⟪T,Q⟫_ℂ).re=0 at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem inversePair_damp_generator (z:ℝ) (i j:Fin d) (ζ:ℂ) (f:F):
    let C:=ζ • inversePairCreator i j
    inverseDamp z ((C-star C) f)=
      ((Real.exp (-z):ℂ)*ζ) • inversePairCreator i j (inverseDamp z f)-
      ((Real.exp z:ℂ)*star ζ) • star (inversePairCreator i j) (inverseDamp z f):=by
  dsimp only
  have he:inverseDamp z (((ζ • inversePairCreator i j)-star (ζ • inversePairCreator i j)) f)=
      ζ • inverseDamp z (inversePairCreator i j f)-star ζ • inverseDamp z (star (inversePairCreator i j) f):=by
    unfold inverseDamp
    simp only [star_smul,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul]
  rw [he,inverseDamp_pairCreate,inverseDamp_pairAnn,smul_smul,smul_smul]
  rw [mul_comm ζ,mul_comm (star ζ)]

theorem inversePair_stationary (z:ℝ) (hz:0<z) (i j:Fin d) (f:F)
    (hmax₁:∀ θ:ℝ,‖inverseDamp z (inversePairRotation i j 1 θ f)‖^2≤‖inverseDamp z f‖^2)
    (hmax₂:∀ θ:ℝ,‖inverseDamp z (inversePairRotation i j Complex.I θ f)‖^2≤‖inverseDamp z f‖^2):
    ⟪inverseDamp z f,inversePairCreator i j (inverseDamp z f)⟫_ℂ=0:=by
  let T:=inverseDamp z f
  let C:=inversePairCreator i j
  let q:=⟪T,C T⟫_ℂ
  have hstar:⟪T,star C T⟫_ℂ=star q:=by
    unfold q
    rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
    exact (inner_conj_symm _ _).symm
  have hh₁:=inversePair_stationary_real z i j 1 f hmax₁
  have hh₂:=inversePair_stationary_real z i j Complex.I f hmax₂
  dsimp only at hh₁ hh₂
  rw [inversePair_damp_generator] at hh₁ hh₂
  change (⟪T,((Real.exp (-z):ℂ)*1) • C T-((Real.exp z:ℂ)*star (1:ℂ)) • star C T⟫_ℂ).re=0 at hh₁
  change (⟪T,((Real.exp (-z):ℂ)*Complex.I) • C T-((Real.exp z:ℂ)*star Complex.I) • star C T⟫_ℂ).re=0 at hh₂
  simp only [inner_sub_right,inner_smul_right,hstar,star_one,mul_one] at hh₁ hh₂
  simp only [Complex.sub_re,←Complex.ofReal_exp, Complex.ofReal_neg, Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.conj_I,Complex.neg_re,Complex.neg_im,zero_mul,mul_zero,sub_zero,zero_sub,one_mul,mul_one] at hh₁ hh₂
  change Real.exp (-z)*q.re-Real.exp z*q.re=0 at hh₁
  simp only [add_zero,neg_zero,mul_zero,mul_neg,neg_neg,sub_zero] at hh₂
  have hcoef:Real.exp (-z)-Real.exp z≠0:= (sub_ne_zero.mpr (ne_of_lt (Real.exp_lt_exp.mpr (by linarith))))
  have hre:q.re=0:=by
    have h:(Real.exp (-z)-Real.exp z)*q.re=0:=by
      linarith only [hh₁]
    exact (mul_eq_zero.mp h).resolve_left hcoef
  have him:q.im=0:=by
    have h:(Real.exp (-z)-Real.exp z)*q.im=0:=by
      linarith only [hh₂]
    exact (mul_eq_zero.mp h).resolve_left hcoef
  exact Complex.ext (by simpa using hre) (by simpa using him)

end YangEvenCuts
