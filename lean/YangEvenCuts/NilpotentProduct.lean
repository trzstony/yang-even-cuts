import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Data.Finset.NoncommProd

/-! Factorization of a finite exponential of mutually commuting
square-zero elements, using the exact algebraic nilpotent exponential. -/
namespace YangEvenCuts
open scoped BigOperators
section
variable {A:Type*} [Ring A] [Module ℚ A]
variable {ι:Type*} [DecidableEq ι]

theorem nilpotent_exp_sqzero (x:A) (hx:x*x=0) : IsNilpotent.exp x=1+x := by
  have h : x^2=0 := by rw [pow_two,hx]
  rw [IsNilpotent.exp_eq_sum h]
  simp [Finset.sum_range_succ]

set_option backward.isDefEq.respectTransparency false in
theorem exp_sum_sqzero (s:Finset ι) (f:ι→A) (hcomm:∀ i j,Commute (f i) (f j))
    (hsq:∀ i,f i*f i=0) :
    IsNilpotent.exp (∑ i∈s,f i) =
      s.noncommProd (fun i=>1+f i) (by
        intro i hi j hj hij
        exact (Commute.one_right (1+f i)).add_right ((Commute.one_left (f j)).add_left (hcomm i j))) := by
  classical
  have hn (i:ι) : IsNilpotent (f i) := ⟨2,by rw [pow_two,hsq]⟩
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,IsNilpotent.exp_zero,Finset.noncommProd_empty]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
    rw [IsNilpotent.exp_add_of_commute (Commute.sum_right _ _ _ (fun j _ => hcomm i j))
      (hn i) (Commute.isNilpotent_sum (fun j _ => hn j) (fun a b _ _ => hcomm a b)),
      nilpotent_exp_sqzero (f i) (hsq i),ih]

end
end YangEvenCuts
