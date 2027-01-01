import YangEvenCuts.TwoCopyCreationExp
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace YangEvenCuts
open scoped BigOperators
section
variable {α A:Type*} [DecidableEq α] [Ring A]

noncomputable def commutingProduct (f:α→A) (hc:∀ i j,Commute (f i) (f j)) (s:Finset α) : A :=
  s.noncommProd f (fun i _ j _ _=>hc i j)

theorem commutingProduct_insert (f:α→A) (hc:∀ i j,Commute (f i) (f j))
    (s:Finset α) (i:α) (hi:i∉s) :
    commutingProduct f hc (insert i s)=f i*commutingProduct f hc s :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hi

set_option backward.isDefEq.respectTransparency false in
theorem one_add_product_powerset (f:α→A) (hc:∀ i j,Commute (f i) (f j)) (s:Finset α) :
    s.noncommProd (fun i=>1+f i) (by
      intro i hi j hj hij
      exact (Commute.one_right (1+f i)).add_right
        ((Commute.one_left (f j)).add_left (hc i j))) =
      ∑ t∈s.powerset,commutingProduct f hc t := by
  induction s using Finset.induction_on with
  | empty => simp [commutingProduct,Finset.noncommProd_empty]
  | insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,ih,Finset.sum_powerset_insert hi]
    rw [add_mul,one_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [commutingProduct_insert f hc t i (fun hit=>hi ((Finset.mem_powerset.mp ht) hit))]

end

section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

theorem copyContraction_exp_powerset (w:ι→ℝ) :
    IsNilpotent.exp (copyContraction w) =
      ∑ t∈(Finset.univ : Finset ι).powerset,
        commutingProduct (fun i=>(w i:ℂ) • copyAnn i) (copyAnn_scaled_comm w) t := by
  rw [copyContraction_exp]
  exact one_add_product_powerset _ _ _

theorem copyCreation_exp_powerset (w:ι→ℝ) :
    IsNilpotent.exp (copyCreation w) =
      ∑ t∈(Finset.univ : Finset ι).powerset,
        commutingProduct (fun i=>(w i:ℂ) • copyCre i) (copyCre_scaled_comm w) t := by
  rw [copyCreation_exp]
  exact one_add_product_powerset _ _ _

theorem star_copyContraction_exp (w:ι→ℝ) :
    star (IsNilpotent.exp (copyContraction w))=IsNilpotent.exp (copyCreation w) := by
  obtain ⟨n,hn⟩ := copyContraction_nilpotent w
  have hm : copyCreation w ^ n=0 := by
    unfold copyCreation
    rw [← star_pow,hn,star_zero]
  rw [IsNilpotent.exp_eq_sum hn,IsNilpotent.exp_eq_sum hm,star_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [star_smul,star_trivial,star_pow,copyCreation]

end
end YangEvenCuts
