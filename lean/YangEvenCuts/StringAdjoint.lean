import YangEvenCuts.StringWalkPhysical
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n:ℕ}

theorem stringAdjoint_grade (v:Form (2*n) 2) (p k:ℕ) (x:PlaneFock n) (hx:x∈stringGrade n (p+k)):
    star (stringMap v p k) x∈stringGrade n p:=by
  induction k generalizing x with
  | zero=>simpa [stringMap] using hx
  | succ k ih=>
    rw [stringMap,star_mul,mul_apply_eq_comp]
    apply ih
    exact stringReverseStep_grade v (p+k) x (by simpa [Nat.add_assoc] using hx)

theorem stringAdjoint_contraction (v:Form (2*n) 2) (hv:IsUnit v) (p k:ℕ) (h:p+k≤n)
    (x:PlaneFock n) (hx:x∈stringGrade n (p+k)):‖star (stringMap v p k) x‖≤‖x‖:=by
  induction k generalizing x with
  | zero=>simp [stringMap]
  | succ k ih=>
    rw [stringMap,star_mul,mul_apply_eq_comp]
    have hx':x∈stringGrade n (p+k+1):=by simpa [Nat.add_assoc] using hx
    exact (ih (by omega) _ (stringReverseStep_grade v (p+k) x hx')).trans
      (stringReverseStep_contraction v hv (p+k) (by omega) x hx')

section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def stringNormalize (x:E):E:=((‖x‖:ℂ)⁻¹) • x

theorem stringNormalize_unit (x:E) (hx:0<‖x‖):‖stringNormalize x‖=1:=by
  unfold stringNormalize
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,inv_mul_cancel₀ hx.ne']

theorem stringNormalize_grade (S:Submodule ℂ E) (x:E) (hx:x∈S):stringNormalize x∈S:=S.smul_mem _ hx

theorem stringNormalize_scale (x:E): (‖x‖:ℂ) • stringNormalize x=x:=by
  unfold stringNormalize
  by_cases hx:x=0
  · simp [hx]
  rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast (norm_pos_iff.mpr hx).ne'),one_smul]

theorem stringNormalize_inner (x:E) (hx:0<‖x‖):Inner.inner ℂ x (stringNormalize x)=(‖x‖:ℂ):=by
  unfold stringNormalize
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  have H:((‖x‖:ℂ):ℂ)≠0:=by exact_mod_cast hx.ne'
  change (‖x‖:ℂ)⁻¹ * (‖x‖:ℂ)^2=_
  field_simp
  <;> ring

theorem stringNormalize_scale_pos (x:E) (a:ℝ) (ha:0<a):
    stringNormalize ((a:ℂ) • x)=stringNormalize x:=by
  unfold stringNormalize
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,smul_smul,Complex.ofReal_mul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by exact_mod_cast ha.ne'),mul_one]

theorem string_round_trip (T:E→ₗ[ℂ] E) (x:E) (hx:‖x‖=1) (hTx:0<‖T x‖)
    (hcap:‖LinearMap.adjoint T (stringNormalize (T x))‖≤1) (ε:ℝ) (hε:0≤ε)
    (hnear:1-ε≤‖T x‖^2) (hT:‖T x‖≤1):
    ‖LinearMap.adjoint T (stringNormalize (T x))-x‖≤Real.sqrt (2*ε):=by
  have Hinner:Inner.inner ℂ x (LinearMap.adjoint T (stringNormalize (T x)))=(‖T x‖:ℂ):=by
    rw [←LinearMap.adjoint_inner_left,LinearMap.adjoint_adjoint,stringNormalize_inner _ hTx]
  rw [norm_sub_rev]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity),norm_sub_sq (𝕜:=ℂ),Hinner,hx,one_pow]
  have H:‖LinearMap.adjoint T (stringNormalize (T x))‖^2≤1:=by nlinarith [norm_nonneg (LinearMap.adjoint T (stringNormalize (T x)))]
  have HTx:1-ε≤‖T x‖:=by nlinarith [mul_nonneg (norm_nonneg (T x)) (sub_nonneg.mpr hT)]
  change 1-2*(‖T x‖:ℂ).re+‖LinearMap.adjoint T (stringNormalize (T x))‖^2≤2*ε
  rw [Complex.ofReal_re]
  linarith

theorem string_normalized_round_trip (T:E→ₗ[ℂ] E) (x:E) (hx:‖x‖=1) (hTx:0<‖T x‖)
    (hcap:‖LinearMap.adjoint T (stringNormalize (T x))‖≤1)
    (ε:ℝ) (hε:0≤ε) (hnear:1-ε≤‖T x‖^2) (hT:‖T x‖≤1):
    let w:=LinearMap.adjoint T (stringNormalize (T x))
    0<‖w‖∧‖stringNormalize w-x‖≤Real.sqrt (2*ε):=by
  dsimp only
  let w:=LinearMap.adjoint T (stringNormalize (T x))
  have Hinner:Inner.inner ℂ x w=(‖T x‖:ℂ):=by
    unfold w
    rw [←LinearMap.adjoint_inner_left,LinearMap.adjoint_adjoint,stringNormalize_inner _ hTx]
  have Hnorm:=norm_inner_le_norm (𝕜:=ℂ) x w
  rw [Hinner,hx,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hTx] at Hnorm
  have hw:0<‖w‖:=hTx.trans_le Hnorm
  refine ⟨hw,?_⟩
  rw [norm_sub_rev]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity),norm_sub_sq (𝕜:=ℂ),hx,stringNormalize_unit _ hw,one_pow]
  have H:Inner.inner ℂ x (stringNormalize w)=(‖T x‖/‖w‖:ℝ):=by
    unfold stringNormalize
    rw [inner_smul_right,Hinner]
    push_cast
    ring
  rw [H]
  have Hratio:‖T x‖≤‖T x‖/‖w‖:=by
    apply (le_div_iff₀ hw).mpr
    exact mul_le_of_le_one_right (norm_nonneg _) hcap
  have HTx:1-ε≤‖T x‖:=by nlinarith [mul_nonneg (norm_nonneg (T x)) (sub_nonneg.mpr hT)]
  change 1-2*((‖T x‖/‖w‖:ℝ):ℂ).re+1≤2*ε
  rw [Complex.ofReal_re]
  linarith

end
end YangEvenCuts
