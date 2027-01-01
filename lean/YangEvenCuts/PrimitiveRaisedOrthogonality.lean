import YangEvenCuts.PrimitiveRaised

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem primitive_raised_inner_zero (x y:CopyFock (Fin d)) (j:ℕ) (hy:MatrixLevel j y)
    (hp:primitiveC d y=0) (a b:ℕ) (hab:b<a) :
    ⟪(primitiveU d^a) x,(primitiveU d^b) y⟫_ℂ=0 := by
  have hs:star (primitiveU d)=primitiveC d:=by rw [← primitiveC_star,star_star]
  induction b generalizing a with
  | zero =>
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    rw [pow_succ',mul_apply_eq_comp,pow_zero,one_apply_eq_self,← LinearMap.adjoint_inner_right,
      ← LinearMap.star_eq_adjoint,hs,hp,inner_zero_right]
  | succ b ih =>
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    rw [show (primitiveU d^(a+1)) x=primitiveU d ((primitiveU d^a) x) by rw [pow_succ',mul_apply_eq_comp],
      ← LinearMap.adjoint_inner_right,← LinearMap.star_eq_adjoint,hs,primitive_raise_lower y j hy hp b,inner_smul_right,
      ih a (by omega),mul_zero]

theorem primitive_divided_orthogonality (x y:CopyFock (Fin d)) (i j l:ℕ)
    (hij:i<j) (hjl:j≤l) (hy:MatrixLevel j y) (hp:primitiveC d y=0) :
    ⟪((l-i).factorial:ℂ)⁻¹ • ((primitiveU d^(l-i)) x),
      ((l-j).factorial:ℂ)⁻¹ • ((primitiveU d^(l-j)) y)⟫_ℂ=0 := by
  rw [inner_smul_left,inner_smul_right,primitive_raised_inner_zero x y j hy hp (l-i) (l-j) (by omega)]
  ring

end
end YangEvenCuts
