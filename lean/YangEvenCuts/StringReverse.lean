import YangEvenCuts.StringAdjacentLoss
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

noncomputable def stringReverseStep (v:Form (2*n) 2) (p:ℕ):FockOp n:=star (stringStep v p)

theorem stringReverseStep_apply (v:Form (2*n) 2) (p:ℕ) (x:PlaneFock n):
    stringReverseStep v p x=((Real.sqrt (pairKappa n (p+1)):ℂ)⁻¹) • twoFormLower v x:=by
  unfold stringReverseStep stringStep
  rw [star_smul,star_star,LinearMap.smul_apply,star_inv₀,Complex.star_def,Complex.conj_ofReal]

theorem stringReverseStep_grade (v:Form (2*n) 2) (p:ℕ) (x:PlaneFock n) (hx:x∈stringGrade n (p+1)):
    stringReverseStep v p x∈stringGrade n p:=by
  obtain ⟨u,rfl⟩:=(stringGrade_mem _ _).mp hx
  refine (stringGrade_mem _ _).mpr ⟨((Real.sqrt (pairKappa n (p+1)):ℂ)⁻¹) • contractGrade v (regrade (by omega) u),?_⟩
  rw [gradeEmbed_smul,contractGrade_embed,gradeEmbed_regrade,stringReverseStep_apply]

theorem stringReverseStep_contraction (v:Form (2*n) 2) (hv:IsUnit v) (p:ℕ) (hp:p<n) (x:PlaneFock n) (hx:x∈stringGrade n (p+1)):
    ‖stringReverseStep v p x‖≤‖x‖:=by
  obtain ⟨u,rfl⟩:=(stringGrade_mem _ _).mp hx
  have H:=(pairAffine_homogeneous (n:=n) (m:=p+1) (by omega) (by omega) (by omega) v hv u).2.2
  have hk:=stringKappa_pos n p hp
  have hs:=Real.sqrt_pos.mpr hk
  rw [stringReverseStep_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,inv_pow,Real.sq_sqrt hk.le]
  exact (inv_mul_le_iff₀ hk).mpr H

theorem stringStep_normSq (v:Form (2*n) 2) (p:ℕ) (hp:p<n) (x:PlaneFock n):
    ‖stringStep v p x‖^2=‖star (twoFormLower v) x‖^2/pairKappa n (p+1):=by
  have hk:=stringKappa_pos n p hp
  rw [stringStep_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr hk),mul_pow,inv_pow,Real.sq_sqrt hk.le,div_eq_mul_inv,mul_comm]

theorem stringReverseStep_normSq (v:Form (2*n) 2) (p:ℕ) (hp:p<n) (x:PlaneFock n):
    ‖stringReverseStep v p x‖^2=‖twoFormLower v x‖^2/pairKappa n (p+1):=by
  have hk:=stringKappa_pos n p hp
  rw [stringReverseStep_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr hk),mul_pow,inv_pow,Real.sq_sqrt hk.le,div_eq_mul_inv,mul_comm]

theorem stringLoss_step_compare (v:Form (2*n) 2) (hv:IsUnit v) (p:ℕ) (hp:1<p) (ht:p+1<n)
    (x:PlaneFock n) (hx:x∈stringGrade n p) (hx1:‖x‖=1):
    let Lm:=1-‖stringReverseStep v (p-1) x‖^2
    let Lp:=1-‖stringStep v p x‖^2
    ((p:ℝ)/((p:ℝ)+1))*(((n:ℝ)-p-1)/((n:ℝ)-p))*Lm≤Lp∧
    Lp≤((p:ℝ)/((p:ℝ)-1))*(((n:ℝ)-p+1)/((n:ℝ)-p))*Lm:=by
  obtain ⟨u,rfl⟩:=(stringGrade_mem _ _).mp hx
  have hu:IsUnit u:=by unfold IsUnit; rw [←gradeEmbed_norm,hx1]; norm_num
  have H:=stringLoss_physical v hv p hp ht u hu
  dsimp only at H ⊢
  rw [stringReverseStep_normSq v (p-1) (by omega),stringStep_normSq v p (by omega),show p-1+1=p by omega]
  have hm:pairKappa n p≠0:=by
    have H:=stringKappa_pos n (p-1) (by omega)
    rw [show p-1+1=p by omega] at H
    exact H.ne'
  have hplus:= (stringKappa_pos n p (by omega)).ne'
  have Hm:(pairKappa n p-‖twoFormLower v (gradeEmbed u)‖^2)/pairKappa n p=1-‖twoFormLower v (gradeEmbed u)‖^2/pairKappa n p:=by rw [sub_div,div_self hm]
  have Hp:(pairKappa n (p+1)-‖star (twoFormLower v) (gradeEmbed u)‖^2)/pairKappa n (p+1)=1-‖star (twoFormLower v) (gradeEmbed u)‖^2/pairKappa n (p+1):=by rw [sub_div,div_self hplus]
  rw [Hm,Hp] at H
  exact H

section
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem string_reverse_norm (T:E→ₗ[ℂ] F) (x:E) (hx:‖x‖=1):
    ‖T x‖^2≤‖LinearMap.adjoint T (T x)‖:=by
  have H:=norm_inner_le_norm (𝕜:=ℂ) x (LinearMap.adjoint T (T x))
  rw [←LinearMap.adjoint_inner_left,LinearMap.adjoint_adjoint,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),hx,one_mul] at H
  exact H

theorem string_reverse_normalized (T:E→ₗ[ℂ] F) (x:E) (hx:‖x‖=1) (hy:0<‖T x‖):
    let y:=((‖T x‖:ℂ)⁻¹) • T x
    ‖y‖=1∧(1-‖LinearMap.adjoint T y‖^2)≤1-‖T x‖^2:=by
  dsimp only
  constructor
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,inv_mul_cancel₀ hy.ne']
  · rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
    have H:=string_reverse_norm T x hx
    have H':‖T x‖≤‖T x‖⁻¹*‖LinearMap.adjoint T (T x)‖:=by
      rw [←div_eq_inv_mul]
      exact (le_div_iff₀ hy).mpr (by simpa [pow_two] using H)
    have H'' := pow_le_pow_left₀ (norm_nonneg _) H' 2
    linarith only [H'']

end
end YangEvenCuts
