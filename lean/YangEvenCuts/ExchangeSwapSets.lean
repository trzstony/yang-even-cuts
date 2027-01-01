import YangEvenCuts.ExchangeReturnParity
import YangEvenCuts.TwoCopyExchangeCoordinates

namespace YangEvenCuts
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

def switchSet (S T M:Finset ι) : Finset ι := (S\M)∪(T∩M)

def singleSet (S T:Finset ι) : Finset ι := (S\T)∪(T\S)

theorem switchSet_mem (S T M:Finset ι) (i:ι) :
    i∈switchSet S T M ↔ (i∉M ∧ i∈S) ∨ (i∈M ∧ i∈T) := by
  simp [switchSet,and_comm]

theorem switchSet_disjoint_comp (S T M N:Finset ι) (h:Disjoint M N) :
    switchSet (switchSet S T M) (switchSet T S M) N=switchSet S T (M∪N) := by
  ext i
  have hd:¬(i∈M ∧ i∈N) := fun h'=>Finset.disjoint_left.mp h h'.1 h'.2
  simp only [switchSet_mem,Finset.mem_union]
  tauto

theorem switchSet_empty (S T:Finset ι) : switchSet S T ∅=S := by simp [switchSet]

theorem switchSet_singleton (S T:Finset ι) (i:ι) (hs:i∉S) (ht:i∈T) :
    switchSet S T {i}=insert i S ∧ switchSet T S {i}=T.erase i := by
  constructor <;> ext j <;> simp only [switchSet_mem,Finset.mem_singleton,
    Finset.mem_insert,Finset.mem_erase] <;> by_cases hj:j=i <;> simp_all

theorem singleSet_switch_invariant (S T M:Finset ι) :
    singleSet (switchSet S T M) (switchSet T S M)=singleSet S T := by
  ext i
  simp only [singleSet,Finset.mem_union,Finset.mem_sdiff,switchSet_mem]
  tauto

theorem sg_erase_self (i:ι) (S:Finset ι) :
    Reused.sg i (S.erase i)=Reused.sg i S := by
  unfold Reused.sg
  congr 2
  ext j
  simp only [Finset.mem_filter,Finset.mem_erase]
  constructor
  · tauto
  · intro h
    exact ⟨⟨ne_of_lt h.2,h.1⟩,h.2⟩

theorem sg_singleSet (i:ι) (S T:Finset ι) :
    Reused.sg i S*Reused.sg i T=Reused.sg i (singleSet S T) := by
  unfold Reused.sg singleSet
  rw [← pow_add]
  have hS : S.filter (· < i) = (S\T).filter (· < i) ∪ (S∩T).filter (· < i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hT : T.filter (· < i) = (T\S).filter (· < i) ∪ (S∩T).filter (· < i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have h₁ : Disjoint ((S\T).filter (· < i)) ((S∩T).filter (· < i)) :=
    Finset.disjoint_left.mpr (fun j h₁ h₂=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp h₁).1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp h₂).1).2)
  have h₂ : Disjoint ((T\S).filter (· < i)) ((S∩T).filter (· < i)) :=
    Finset.disjoint_left.mpr (fun j h₁ h₂=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp h₁).1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp h₂).1).1)
  have h₃ : Disjoint ((S\T).filter (· < i)) ((T\S).filter (· < i)) :=
    Finset.disjoint_left.mpr (fun j h₁ h₂=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp h₁).1).2 (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₂).1).1)
  rw [hS,hT,Finset.card_union_of_disjoint h₁,Finset.card_union_of_disjoint h₂,Finset.filter_union,Finset.card_union_of_disjoint h₃]
  rw [show ((S\T).filter (· < i)).card + ((S∩T).filter (· < i)).card+
    (((T\S).filter (· < i)).card+((S∩T).filter (· < i)).card)=
    ((S\T).filter (· < i)).card+((T\S).filter (· < i)).card+2*((S∩T).filter (· < i)).card by omega,
    pow_add,pow_mul]
  norm_num

end
end YangEvenCuts
