import YangEvenCuts.PrimitiveBinomial

namespace YangEvenCuts
open scoped BigOperators

theorem primitiveBinomial_step_weight (n j:ℕ) (hj:j≤n) (t:ℝ) :
    ((j+1:ℕ):ℝ)*primitiveBinomialMass (n+1) t (j+1)=
      ((n+1:ℕ):ℝ)*t*primitiveBinomialMass n t j := by
  have he:((j+1:ℕ):ℝ)*((n+1).choose (j+1):ℝ)=((n+1:ℕ):ℝ)*(n.choose j:ℝ):=by
    exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n j).symm)
  unfold primitiveBinomialMass
  rw [pow_succ',show n+1-(j+1)=n-j by omega]
  calc
    _ = (((j+1:ℕ):ℝ)*((n+1).choose (j+1):ℝ))*t*t^j*(1-t)^(n-j):=by ring
    _ = _:=by rw [he]; ring

theorem primitiveBinomial_mean (n:ℕ) (t:ℝ) :
    ∑ j∈Finset.range (n+1),(j:ℝ)*primitiveBinomialMass n t j=(n:ℝ)*t := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero,zero_mul,add_zero]
    have he:(∑ j∈Finset.range (n+1),((j+1:ℕ):ℝ)*primitiveBinomialMass (n+1) t (j+1))=
      ∑ j∈Finset.range (n+1),((n+1:ℕ):ℝ)*t*primitiveBinomialMass n t j:=by
      apply Finset.sum_congr rfl
      intro j hj
      exact primitiveBinomial_step_weight n j (by have :=Finset.mem_range.mp hj; omega) t
    rw [he,← Finset.mul_sum,primitiveBinomial_sum,mul_one]

theorem primitiveBinomial_factorial_second (n:ℕ) (t:ℝ) :
    ∑ j∈Finset.range (n+1),(j:ℝ)*((j:ℝ)-1)*primitiveBinomialMass n t j=(n:ℝ)*((n:ℝ)-1)*t^2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero,zero_mul,add_zero]
    have he:(∑ j∈Finset.range (n+1),((j+1:ℕ):ℝ)*(((j+1:ℕ):ℝ)-1)*primitiveBinomialMass (n+1) t (j+1))=
      ∑ j∈Finset.range (n+1),((n+1:ℕ):ℝ)*t*((j:ℝ)*primitiveBinomialMass n t j):=by
      apply Finset.sum_congr rfl
      intro j hj
      have hh:=primitiveBinomial_step_weight n j (by have :=Finset.mem_range.mp hj; omega) t
      calc
        _ = ((j+1:ℕ):ℝ)*primitiveBinomialMass (n+1) t (j+1)*(j:ℝ):=by push_cast; ring
        _ = _:=by rw [hh]; ring
    rw [he,← Finset.mul_sum,primitiveBinomial_mean]
    push_cast
    ring

theorem primitiveBinomial_variance (n:ℕ) (t:ℝ) :
    ∑ j∈Finset.range (n+1),((j:ℝ)-(n:ℝ)*t)^2*primitiveBinomialMass n t j=(n:ℝ)*t*(1-t) := by
  have he:(∑ j∈Finset.range (n+1),((j:ℝ)-(n:ℝ)*t)^2*primitiveBinomialMass n t j)=
    ∑ j∈Finset.range (n+1),((j:ℝ)*((j:ℝ)-1)*primitiveBinomialMass n t j+
      (1-2*(n:ℝ)*t)*((j:ℝ)*primitiveBinomialMass n t j)+((n:ℝ)*t)^2*primitiveBinomialMass n t j):=by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    primitiveBinomial_factorial_second,primitiveBinomial_mean,primitiveBinomial_sum]
  ring

end YangEvenCuts
