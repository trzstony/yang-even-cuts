import YangEvenCuts.ExchangeGlobalExpansion

namespace YangEvenCuts
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

abbrev FourSets (ι:Type*) := Finset ι × Finset ι × Finset ι × Finset ι

def removalLabelsOK (q:FourSets ι) : Prop :=
  Disjoint q.1 q.2.2.1 ∧ Disjoint q.1 q.2.2.2 ∧
  Disjoint q.2.1 q.2.2.1 ∧ Disjoint q.2.1 q.2.2.2

instance (q:FourSets ι):Decidable (removalLabelsOK q) := by unfold removalLabelsOK; infer_instance

def returnLabelsOK (q:FourSets ι) : Prop :=
  q.2.2.1 ⊆ singleSet q.1 q.2.1 ∧ q.2.2.2 ⊆ q.1∩q.2.1

instance (q:FourSets ι):Decidable (returnLabelsOK q) := by unfold returnLabelsOK; infer_instance

/-- (K,L,I,J) ↦ (K∪I,L∪J,I△J,I∩J). -/
def removalToReturn (q:FourSets ι) : FourSets ι :=
  (q.1∪q.2.2.1,q.2.1∪q.2.2.2,singleSet q.2.2.1 q.2.2.2,q.2.2.1∩q.2.2.2)

/-- (S,T,M,D) ↦ (S\I,T\J,I,J), I=(S∩M)∪D and J=(T∩M)∪D. -/
def returnToRemoval (q:FourSets ι) : FourSets ι :=
  let I := (q.1∩q.2.2.1)∪q.2.2.2
  let J := (q.2.1∩q.2.2.1)∪q.2.2.2
  (q.1\I,q.2.1\J,I,J)

theorem removalLabels_pointwise (q:FourSets ι) :
    removalLabelsOK q ↔ ∀ a:ι,
      ¬(a∈q.1 ∧ a∈q.2.2.1) ∧ ¬(a∈q.1 ∧ a∈q.2.2.2) ∧
      ¬(a∈q.2.1 ∧ a∈q.2.2.1) ∧ ¬(a∈q.2.1 ∧ a∈q.2.2.2) := by
  simp only [removalLabelsOK,Finset.disjoint_left]
  constructor
  · intro h a
    exact ⟨fun hh=>h.1 hh.1 hh.2,fun hh=>h.2.1 hh.1 hh.2,
      fun hh=>h.2.2.1 hh.1 hh.2,fun hh=>h.2.2.2 hh.1 hh.2⟩
  · intro h
    exact ⟨fun a hh hhh=>(h a).1 ⟨hh,hhh⟩,fun a hh hhh=>(h a).2.1 ⟨hh,hhh⟩,
      fun a hh hhh=>(h a).2.2.1 ⟨hh,hhh⟩,fun a hh hhh=>(h a).2.2.2 ⟨hh,hhh⟩⟩

theorem returnLabels_pointwise (q:FourSets ι) :
    returnLabelsOK q ↔ ∀ a:ι, (a∈q.2.2.1 → (a∈q.1 ∧ a∉q.2.1) ∨
      (a∈q.2.1 ∧ a∉q.1)) ∧ (a∈q.2.2.2 → a∈q.1 ∧ a∈q.2.1) := by
  simp only [returnLabelsOK,singleSet,Finset.subset_iff,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
  exact forall_and.symm

theorem removalToReturn_ok (q:FourSets ι) (h:removalLabelsOK q) :
    returnLabelsOK (removalToReturn q) := by
  rw [returnLabels_pointwise]
  intro a
  have ha := (removalLabels_pointwise q).mp h a
  simp only [removalToReturn,singleSet,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
  tauto

theorem returnToRemoval_ok (q:FourSets ι) (h:returnLabelsOK q) :
    removalLabelsOK (returnToRemoval q) := by
  rw [removalLabels_pointwise]
  intro a
  have ha := (returnLabels_pointwise q).mp h a
  simp only [returnToRemoval,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
  tauto

theorem removalToReturn_inverse (q:FourSets ι) (h:removalLabelsOK q) :
    returnToRemoval (removalToReturn q)=q := by
  obtain ⟨K,L,I,J⟩:=q
  apply Prod.ext
  · ext a
    have ha := (removalLabels_pointwise _).mp h a
    simp only [removalToReturn,returnToRemoval,singleSet,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter] at *
    tauto
  · apply Prod.ext
    · ext a
      have ha := (removalLabels_pointwise _).mp h a
      simp only [removalToReturn,returnToRemoval,singleSet,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter] at *
      tauto
    · apply Prod.ext <;> ext a <;>
        have ha := (removalLabels_pointwise _).mp h a <;>
        simp only [removalToReturn,returnToRemoval,singleSet,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter] at * <;> tauto

theorem returnToRemoval_inverse (q:FourSets ι) (h:returnLabelsOK q) :
    removalToReturn (returnToRemoval q)=q := by
  obtain ⟨S,T,M,D⟩:=q
  apply Prod.ext
  · ext a
    have ha := (returnLabels_pointwise _).mp h a
    simp only [removalToReturn,returnToRemoval,singleSet,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter] at *
    tauto
  · apply Prod.ext
    · ext a
      have ha := (returnLabels_pointwise _).mp h a
      simp only [removalToReturn,returnToRemoval,singleSet,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter] at *
      tauto
    · apply Prod.ext <;> ext a <;>
        have ha := (returnLabels_pointwise _).mp h a <;>
        simp only [removalToReturn,returnToRemoval,singleSet,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter] at * <;> tauto

def exchangeLabelsEquiv : {q:FourSets ι // removalLabelsOK q} ≃ {q:FourSets ι // returnLabelsOK q} where
  toFun q := ⟨removalToReturn q.val,removalToReturn_ok _ q.property⟩
  invFun q := ⟨returnToRemoval q.val,returnToRemoval_ok _ q.property⟩
  left_inv q := Subtype.ext (removalToReturn_inverse _ q.property)
  right_inv q := Subtype.ext (returnToRemoval_inverse _ q.property)

theorem removalToReturn_swapped (K L I J:Finset ι) (h:removalLabelsOK (K,L,I,J)) :
    switchSet (K∪I) (L∪J) (singleSet I J)=K∪J ∧
    switchSet (L∪J) (K∪I) (singleSet I J)=L∪I := by
  constructor <;> ext a <;>
    have ha:=(removalLabels_pointwise _).mp h a <;>
    simp only [switchSet_mem,singleSet,Finset.mem_union,Finset.mem_sdiff] at * <;> tauto

end
end YangEvenCuts
