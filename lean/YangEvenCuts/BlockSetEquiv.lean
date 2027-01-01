import YangEvenCuts.WeightedWedgeHomogeneous
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic

namespace YangEvenCuts
open scoped BigOperators
section
variable {d e:ℕ}

def blockLeft (S:Finset (Fin (d+e))) : Finset (Fin d) :=
  Finset.univ.filter (fun i=>Fin.castAdd e i∈S)

def blockRight (S:Finset (Fin (d+e))) : Finset (Fin e) :=
  Finset.univ.filter (fun i=>Fin.natAdd d i∈S)

def blockUnion (I:Finset (Fin d)) (J:Finset (Fin e)) : Finset (Fin (d+e)) :=
  I.map (Fin.castAddEmb e)∪J.map (Fin.natAddEmb d)

theorem castAdd_ne_natAdd (i:Fin d) (j:Fin e) : Fin.castAdd e i≠Fin.natAdd d j := by
  intro h
  have he:=congrArg Fin.val h
  change i.val=d+j.val at he
  omega

theorem blockMap_disjoint (I:Finset (Fin d)) (J:Finset (Fin e)) :
    Disjoint (I.map (Fin.castAddEmb e)) (J.map (Fin.natAddEmb d)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hi
  obtain ⟨b,hb,he⟩:=Finset.mem_map.mp hj
  exact castAdd_ne_natAdd a b he.symm

theorem blockUnion_mem_left (I:Finset (Fin d)) (J:Finset (Fin e)) (i:Fin d) :
    Fin.castAdd e i∈blockUnion I J ↔ i∈I := by
  unfold blockUnion
  rw [Finset.mem_union]
  change ((Fin.castAddEmb e) i∈I.map (Fin.castAddEmb e) ∨ Fin.castAdd e i∈J.map (Fin.natAddEmb d)) ↔ _
  rw [Finset.mem_map']
  have hn:Fin.castAdd e i∉J.map (Fin.natAddEmb d):=by
    intro h
    obtain ⟨j,hj,he⟩:=Finset.mem_map.mp h
    exact castAdd_ne_natAdd i j he.symm
  simp [hn]

theorem blockUnion_mem_right (I:Finset (Fin d)) (J:Finset (Fin e)) (j:Fin e) :
    Fin.natAdd d j∈blockUnion I J ↔ j∈J := by
  unfold blockUnion
  rw [Finset.mem_union]
  change (Fin.natAdd d j∈I.map (Fin.castAddEmb e) ∨ (Fin.natAddEmb d) j∈J.map (Fin.natAddEmb d)) ↔ _
  rw [Finset.mem_map']
  have hn:Fin.natAdd d j∉I.map (Fin.castAddEmb e):=by
    intro h
    obtain ⟨i,hi,he⟩:=Finset.mem_map.mp h
    exact castAdd_ne_natAdd i j he
  simp [hn]

theorem blockLeft_union (I:Finset (Fin d)) (J:Finset (Fin e)) :
    blockLeft (blockUnion I J)=I := by
  ext i
  simp [blockLeft,blockUnion_mem_left]

theorem blockRight_union (I:Finset (Fin d)) (J:Finset (Fin e)) :
    blockRight (blockUnion I J)=J := by
  ext i
  simp [blockRight,blockUnion_mem_right]

theorem blockUnion_split (S:Finset (Fin (d+e))) :
    blockUnion (blockLeft S) (blockRight S)=S := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [blockUnion_mem_left,blockLeft]
  · intro j
    simp [blockUnion_mem_right,blockRight]

def blockSetEquiv (d e:ℕ) : Finset (Fin (d+e)) ≃ Finset (Fin d)×Finset (Fin e) where
  toFun S:=(blockLeft S,blockRight S)
  invFun P:=blockUnion P.1 P.2
  left_inv S:=blockUnion_split S
  right_inv P:=Prod.ext (blockLeft_union P.1 P.2) (blockRight_union P.1 P.2)

theorem blockUnion_card (I:Finset (Fin d)) (J:Finset (Fin e)) :
    (blockUnion I J).card=I.card+J.card := by
  unfold blockUnion
  rw [Finset.card_union_of_disjoint (blockMap_disjoint I J),Finset.card_map,Finset.card_map]

theorem blockUnion_union (I K:Finset (Fin d)) (J L:Finset (Fin e)) :
    blockUnion I J∪blockUnion K L=blockUnion (I∪K) (J∪L) := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro a
    simp [Finset.mem_union,blockUnion_mem_left]
  · intro a
    simp [Finset.mem_union,blockUnion_mem_right]

theorem blockUnion_disjoint_iff (I K:Finset (Fin d)) (J L:Finset (Fin e)) :
    Disjoint (blockUnion I J) (blockUnion K L) ↔ Disjoint I K ∧ Disjoint J L := by
  constructor
  · intro h
    constructor <;> apply Finset.disjoint_left.mpr
    · intro i hi hk
      exact Finset.disjoint_left.mp h ((blockUnion_mem_left I J i).mpr hi) ((blockUnion_mem_left K L i).mpr hk)
    · intro j hj hl
      exact Finset.disjoint_left.mp h ((blockUnion_mem_right I J j).mpr hj) ((blockUnion_mem_right K L j).mpr hl)
  · intro h
    apply Finset.disjoint_left.mpr
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro a ha hb
      exact Finset.disjoint_left.mp h.1 ((blockUnion_mem_left I J a).mp ha) ((blockUnion_mem_left K L a).mp hb)
    · intro a ha hb
      exact Finset.disjoint_left.mp h.2 ((blockUnion_mem_right I J a).mp ha) ((blockUnion_mem_right K L a).mp hb)

end
end YangEvenCuts
