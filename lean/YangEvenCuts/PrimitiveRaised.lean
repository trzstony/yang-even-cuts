import YangEvenCuts.PrimitiveMatrixCAR

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem primitive_commutator_step (x:CopyFock (Fin d)) (j:ℕ) (hx:MatrixLevel j x) :
    primitiveC d (primitiveU d x)=primitiveU d (primitiveC d x)+((d:ℂ)-2*(j:ℂ)) • x := by
  have hh:=primitive_commutator_level x j hx
  simp only [LinearMap.sub_apply,mul_apply_eq_comp] at hh
  exact sub_eq_iff_eq_add'.mp hh

theorem primitive_raise_lower (v:CopyFock (Fin d)) (i:ℕ) (hv:MatrixLevel i v) (hp:primitiveC d v=0) (k:ℕ) :
    primitiveC d ((primitiveU d^(k+1)) v)=
      (((k+1:ℕ):ℂ)*((d:ℂ)-2*(i:ℂ)-(k:ℂ))) • ((primitiveU d^k) v) := by
  induction k with
  | zero =>
    simp only [zero_add,pow_one,Nat.cast_one,Nat.cast_zero,sub_zero,one_mul,pow_zero,one_apply_eq_self]
    rw [primitive_commutator_step v i hv,hp,map_zero,zero_add]
  | succ k ih =>
    have hgrade:=primitiveU_pow_level v i (k+1) hv
    rw [pow_succ',mul_apply_eq_comp,primitive_commutator_step _ (i+(k+1)) hgrade,ih,map_smul,← mul_apply_eq_comp,← pow_succ']
    push_cast
    module

theorem primitive_raise_norm_step (v:CopyFock (Fin d)) (i:ℕ) (hv:MatrixLevel i v) (hp:primitiveC d v=0) (k:ℕ) :
    ‖(primitiveU d^(k+1)) v‖^2=((k+1:ℕ):ℝ)*((d:ℝ)-2*(i:ℝ)-(k:ℝ))*‖(primitiveU d^k) v‖^2 := by
  let w:=(primitiveU d^k) v
  have hstar:star (primitiveU d)=primitiveC d:=by rw [← primitiveC_star,star_star]
  have he:⟪primitiveU d w,primitiveU d w⟫_ℂ=⟪w,primitiveC d (primitiveU d w)⟫_ℂ:=by
    rw [← LinearMap.adjoint_inner_right,← LinearMap.star_eq_adjoint,hstar]
  have hh:=primitive_raise_lower v i hv hp k
  rw [pow_succ',mul_apply_eq_comp] at hh
  change primitiveC d (primitiveU d w)=_ at hh
  rw [hh,inner_smul_right,inner_self_eq_norm_sq_to_K] at he
  change (‖primitiveU d w‖^2:ℂ)=(((k+1:ℕ):ℂ)*((d:ℂ)-2*(i:ℂ)-(k:ℂ)))*⟪w,w⟫_ℂ at he
  rw [inner_self_eq_norm_sq_to_K] at he
  rw [show (primitiveU d^(k+1)) v=primitiveU d w by unfold w; rw [pow_succ',mul_apply_eq_comp]]
  change ‖primitiveU d w‖^2=_
  have hre:=congrArg Complex.re he
  simp [pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im] at hre ⊢
  simpa only [Nat.cast_add,Nat.cast_one,w] using hre

theorem primitive_raise_norm_factorial (v:CopyFock (Fin d)) (i:ℕ) (hv:MatrixLevel i v) (hp:primitiveC d v=0)
    (hi:2*i≤d) (k:ℕ) (hk:k≤d-2*i) :
    ‖(primitiveU d^k) v‖^2=((k.factorial:ℝ)^2*((d-2*i).choose k:ℝ))*‖v‖^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [primitive_raise_norm_step v i hv hp,ih (by omega),Nat.factorial_succ]
    have he: (k+1)*((d-2*i).choose (k+1))=((d-2*i)-k)*((d-2*i).choose k):=by
      simpa only [Nat.mul_comm] using Nat.choose_succ_right_eq (d-2*i) k
    have he':((k+1:ℕ):ℝ)*((d-2*i).choose (k+1):ℝ)=
        ((d:ℝ)-2*(i:ℝ)-(k:ℝ))*((d-2*i).choose k:ℝ):=by
      have hcast:=congrArg (fun n:ℕ=>(n:ℝ)) he
      push_cast [Nat.cast_sub (show k≤d-2*i by omega),Nat.cast_sub hi] at hcast
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hcast
    push_cast at he' ⊢
    calc
      _ = ((k:ℝ)+1)*(k.factorial:ℝ)^2*‖v‖^2*(((d:ℝ)-2*(i:ℝ)-(k:ℝ))*((d-2*i).choose k:ℝ)):=by ring
      _ = _:=by rw [← he']; ring

theorem primitive_divided_power_norm (v:CopyFock (Fin d)) (i:ℕ) (hv:MatrixLevel i v) (hp:primitiveC d v=0)
    (hi:2*i≤d) (k:ℕ) (hk:k≤d-2*i) :
    ‖((k.factorial:ℂ)⁻¹) • ((primitiveU d^k) v)‖^2=((d-2*i).choose k:ℝ)*‖v‖^2 := by
  rw [norm_smul,mul_pow,norm_inv,Complex.norm_natCast,primitive_raise_norm_factorial v i hv hp hi k hk]
  have h:k.factorial≠0:=Nat.factorial_ne_zero _
  field_simp
  <;> ring

end
end YangEvenCuts
