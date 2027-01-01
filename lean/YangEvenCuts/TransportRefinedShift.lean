import YangEvenCuts.TransportPolarPower
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def shiftedResidual (B U:EndOp E) (c:ℝ) (l:ℕ):EndOp E:=
  B*U^l-U^l*B-((l:ℝ)*c:ℂ) • U^l

theorem shiftedResidual_zero (B U:EndOp E) (c:ℝ) : shiftedResidual B U c 0=0 := by
  unfold shiftedResidual
  simp

theorem shiftedResidual_succ (B U:EndOp E) (c:ℝ) (l:ℕ):
    shiftedResidual B U c (l+1)=U*shiftedResidual B U c l+(B*U-U*B-(c:ℂ) • U)*U^l := by
  unfold shiftedResidual
  rw [pow_succ',Nat.cast_succ,Complex.ofReal_add,Complex.ofReal_one,add_mul,one_mul,add_smul]
  simp only [mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm]
  simp only [mul_assoc]
  abel

theorem shiftedResidual_bound (B U:EndOp E) (c M:ℝ) (hM:0≤M)
    (hU:∀ y,‖U y‖≤‖y‖) (l:ℕ) (x:E)
    (hstep:∀ j<l,‖(B*U-U*B-(c:ℂ) • U) ((U^j) x)‖≤M*‖x‖):
    ‖shiftedResidual B U c l x‖≤(l:ℝ)*M*‖x‖ := by
  induction l with
  | zero => rw [shiftedResidual_zero,LinearMap.zero_apply]; simp
  | succ l ih =>
    rw [shiftedResidual_succ,LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp]
    calc
      _≤‖U (shiftedResidual B U c l x)‖+‖(B*U-U*B-(c:ℂ) • U) ((U^l) x)‖:=norm_add_le _ _
      _≤(l:ℝ)*M*‖x‖+M*‖x‖:=add_le_add ((hU _).trans (ih (fun j hj=>hstep j (by omega)))) (hstep l (by omega))
      _=_:=by push_cast; ring

theorem transport_refined_positive (A:EndOp E) (c M:ℝ) (hM:0≤M) (l:ℕ) (x:E)
    (hstep:∀ j<l,‖(star A*A-A*star A-(c:ℂ) • 1) (((transportPolar A)^j) x)‖≤M*‖x‖):
    ‖shiftedResidual (A*star A) (transportPolar A) c l x‖≤(l:ℝ)*M*‖x‖ := by
  apply shiftedResidual_bound _ _ _ M hM (transportPolar_contract A) l x
  intro j hj
  rw [transport_polar_comm,show transportPolar A*(star A*A-A*star A)-(c:ℂ) • transportPolar A=
    transportPolar A*(star A*A-A*star A-(c:ℂ) • 1) by simp only [mul_sub,mul_smul_comm,mul_one],mul_apply_eq_comp]
  exact (transportPolar_contract A _).trans (hstep j hj)

theorem transport_refined_negative (A:EndOp E) (c M:ℝ) (hM:0≤M) (l:ℕ) (x:E)
    (hstep:∀ j,1≤j→j≤l→‖(star A*A-A*star A-(c:ℂ) • 1) (((star (transportPolar A))^j) x)‖≤M*‖x‖):
    ‖shiftedResidual (A*star A) (star (transportPolar A)) (-c) l x‖≤(l:ℝ)*M*‖x‖ := by
  apply shiftedResidual_bound _ _ _ M hM (transportPolar_star_contract A) l x
  intro j hj
  rw [transport_polar_star_comm]
  have he:-(star A*A-A*star A)*star (transportPolar A)-((-c:ℝ):ℂ) • star (transportPolar A)=
      -(star A*A-A*star A-(c:ℂ) • 1)*star (transportPolar A):=by
    simp only [Complex.ofReal_neg,neg_smul,neg_mul,sub_mul,smul_mul_assoc,one_mul]; abel
  rw [he,neg_mul,LinearMap.neg_apply,norm_neg,mul_apply_eq_comp]
  simpa only [pow_succ',mul_apply_eq_comp] using hstep (j+1) (by omega) (by omega)
end
end YangEvenCuts
