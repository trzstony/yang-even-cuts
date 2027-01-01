import YangEvenCuts.InverseGraphPairRows
import YangEvenCuts.PairOccupation
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inversePairCoords_empty : pairCoords (∅:Finset (Fin n))=∅:=by simp [pairCoords]

theorem inversePairCoords_singleton (p:Fin n):pairCoords {p}={evenCoord p,oddCoord p}:=by
  simp [pairCoords,Finset.singleton_union]

theorem inversePairCoords_insert (p:Fin n) (I:Finset (Fin n)):
    pairCoords (insert p I)=insert (evenCoord p) (insert (oddCoord p) (pairCoords I)):=by
  rw [show insert p I={p}∪I by simp, pairCoords_union,inversePairCoords_singleton]
  ext j
  simp [or_assoc]

theorem inversePairCoords_erase (p:Fin n) (I:Finset (Fin n)):
    ((pairCoords I).erase (evenCoord p)).erase (oddCoord p)=pairCoords (I.erase p):=by
  ext j
  have H:=inverseCoord_cases j
  rcases H with H|H
  · rw [H]
    simp only [Finset.mem_erase,even_mem_pairCoords]
    have h1:evenCoord (inversePlaneOf j)≠oddCoord p:=even_ne_odd _ _
    have h2:evenCoord (inversePlaneOf j)≠evenCoord p↔inversePlaneOf j≠p:=(evenCoord_injective n).ne_iff
    simp [h1,h2,and_comm]
  · rw [H]
    simp only [Finset.mem_erase,odd_mem_pairCoords]
    have h1:oddCoord (inversePlaneOf j)≠evenCoord p:=(even_ne_odd _ _).symm
    have h2:oddCoord (inversePlaneOf j)≠oddCoord p↔inversePlaneOf j≠p:=(oddCoord_injective n).ne_iff
    simp [h1,h2,and_comm]

theorem inversePairCoords_min (I:Finset (Fin n)) (hI:I.Nonempty):
    ∃ h:(pairCoords I).Nonempty,(pairCoords I).min' h=evenCoord (I.min' hI):=by
  have hmem:evenCoord (I.min' hI)∈pairCoords I:=even_mem_pairCoords.mpr (Finset.min'_mem _ _)
  have hP:(pairCoords I).Nonempty:=⟨_,hmem⟩
  refine ⟨hP,le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ ?_)⟩
  intro j hj
  rcases inverseCoord_cases j with h|h
  · rw [h] at hj ⊢
    have H:=Finset.min'_le I (inversePlaneOf j) (even_mem_pairCoords.mp hj)
    change 2*(I.min' hI).val ≤ 2*(inversePlaneOf j).val
    exact Nat.mul_le_mul_left 2 H
  · rw [h] at hj ⊢
    have H:=Finset.min'_le I (inversePlaneOf j) (odd_mem_pairCoords.mp hj)
    change 2*(I.min' hI).val ≤ 2*(inversePlaneOf j).val+1
    exact Nat.le_trans (Nat.mul_le_mul_left 2 H) (Nat.le_succ _)

theorem inverseOccupied_pairCoords (I:Finset (Fin n)):
    occupiedPlanes (pairCoords I)=I:=by
  ext i
  simp [occupiedPlanes,even_mem_pairCoords,odd_mem_pairCoords]

theorem inverseOccupied_erasePair (S:Finset (Fin (2*n))) (p:Fin n):
    occupiedPlanes ((S.erase (evenCoord p)).erase (oddCoord p))=(occupiedPlanes S).erase p:=by
  ext i
  simp only [occupiedPlanes,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
  have h1:evenCoord i≠oddCoord p:=even_ne_odd _ _
  have h2:oddCoord i≠evenCoord p:=(even_ne_odd _ _).symm
  have h3:evenCoord i≠evenCoord p↔i≠p:=(evenCoord_injective n).ne_iff
  have h4:oddCoord i≠oddCoord p↔i≠p:=(oddCoord_injective n).ne_iff
  simp [h1,h2,h3,h4,and_assoc,and_left_comm]

end YangEvenCuts
