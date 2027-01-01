import YangEvenCuts.WedgeMaskSign

namespace YangEvenCuts
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

abbrev ThreeSets (ι:Type*) := Finset ι × Finset ι × Finset ι

def wedgeMaskOK (q:ThreeSets ι) : Prop :=
  q.2.2⊆singleSet q.1 q.2.1 ∧ Disjoint q.1 q.2.1

instance (q:ThreeSets ι):Decidable (wedgeMaskOK q) := by unfold wedgeMaskOK; infer_instance

def wedgePairOK (q:FourSets ι) : Prop :=
  Disjoint q.1 q.2.1 ∧ Disjoint q.2.2.1 q.2.2.2 ∧ q.1∪q.2.1=q.2.2.1∪q.2.2.2

instance (q:FourSets ι):Decidable (wedgePairOK q) := by unfold wedgePairOK; infer_instance

def maskToPair (q:ThreeSets ι) : FourSets ι :=
  (q.1,q.2.1,switchSet q.1 q.2.1 q.2.2,switchSet q.2.1 q.1 q.2.2)

def pairToMask (q:FourSets ι) : ThreeSets ι :=
  (q.1,q.2.1,singleSet q.1 q.2.2.1)

theorem maskToPair_ok (q:ThreeSets ι) (h:wedgeMaskOK q) : wedgePairOK (maskToPair q) := by
  obtain ⟨S,T,M⟩:=q
  refine ⟨h.2,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have hh:¬(i∈S ∧ i∈T):=fun hh=>Finset.disjoint_left.mp h.2 hh.1 hh.2
    simp only [maskToPair,switchSet_mem] at hi hj
    tauto
  · ext i
    simp only [maskToPair,Finset.mem_union,switchSet_mem]
    tauto

theorem pairToMask_ok (q:FourSets ι) (h:wedgePairOK q) : wedgeMaskOK (pairToMask q) := by
  obtain ⟨S,T,S',T'⟩:=q
  refine ⟨?_,h.1⟩
  intro i hi
  have hS:¬(i∈S ∧ i∈T):=fun hh=>Finset.disjoint_left.mp h.1 hh.1 hh.2
  have hS':¬(i∈S' ∧ i∈T'):=fun hh=>Finset.disjoint_left.mp h.2.1 hh.1 hh.2
  have he := congrArg (fun s:Finset ι=>i∈s) h.2.2
  simp only [Prod.fst,Prod.snd,Finset.mem_union] at he
  simp only [pairToMask,singleSet,Finset.mem_sdiff,Finset.mem_union] at hi ⊢
  tauto

theorem maskToPair_inverse (q:ThreeSets ι) (h:wedgeMaskOK q) : pairToMask (maskToPair q)=q := by
  obtain ⟨S,T,M⟩:=q
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  ext i
  have hm:=h.1 (x:=i)
  have hS:¬(i∈S ∧ i∈T):=fun hh=>Finset.disjoint_left.mp h.2 hh.1 hh.2
  simp only [pairToMask,maskToPair,singleSet,Finset.mem_union,Finset.mem_sdiff,switchSet_mem] at hm ⊢
  tauto

theorem pairToMask_inverse (q:FourSets ι) (h:wedgePairOK q) : maskToPair (pairToMask q)=q := by
  obtain ⟨S,T,S',T'⟩:=q
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  apply Prod.ext <;> ext i <;>
    have hS:¬(i∈S ∧ i∈T):=fun hh=>Finset.disjoint_left.mp h.1 hh.1 hh.2 <;>
    have hS':¬(i∈S' ∧ i∈T'):=fun hh=>Finset.disjoint_left.mp h.2.1 hh.1 hh.2 <;>
    have he := congrArg (fun s:Finset ι=>i∈s) h.2.2 <;>
    simp only [maskToPair,pairToMask,singleSet,Finset.mem_union,Finset.mem_sdiff,switchSet_mem,Prod.fst,Prod.snd] at he ⊢ <;> tauto

def wedgeMaskEquiv : {q:ThreeSets ι // wedgeMaskOK q} ≃ {q:FourSets ι // wedgePairOK q} where
  toFun q:=⟨maskToPair q.val,maskToPair_ok _ q.property⟩
  invFun q:=⟨pairToMask q.val,pairToMask_ok _ q.property⟩
  left_inv q:=Subtype.ext (maskToPair_inverse _ q.property)
  right_inv q:=Subtype.ext (pairToMask_inverse _ q.property)

end
end YangEvenCuts
