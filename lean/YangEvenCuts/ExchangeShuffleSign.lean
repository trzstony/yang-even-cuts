import YangEvenCuts.TwoCopyRemovalCoordinates
import YangEvenCuts.GradeFock
import YangEvenCuts.ShuffleAlgebra

namespace YangEvenCuts
open scoped BigOperators

theorem shuffleSign_prod_sg {d:ℕ} (K S:Finset (Fin d)) :
    shuffleSign K S=∏ i∈K,Reused.sg i S := by
  induction K using Finset.induction_on with
  | empty => simp [shuffleSign]
  | insert i K hi ih =>
    rw [show insert i K={i}∪K by simp,shuffleSign_union_left _ _ _ (by simp [hi]),
      singleton_shuffleSign,ih,Finset.singleton_union,Finset.prod_insert hi]
    rfl

theorem removalPairSign_shuffle {d:ℕ} (K S T:Finset (Fin d)) :
    removalPairSign K S T=shuffleSign K S*shuffleSign K T := by
  rw [shuffleSign_prod_sg,shuffleSign_prod_sg,← Finset.prod_mul_distrib]
  rfl

theorem shuffleSign_symmDiff_left {d:ℕ} (K L S:Finset (Fin d)) :
    shuffleSign K S*shuffleSign L S=shuffleSign ((K\L)∪(L\K)) S := by
  have hK:K=(K\L)∪(K∩L) := by ext i; simp <;> tauto
  have hL:L=(L\K)∪(K∩L) := by ext i; simp <;> tauto
  have h₁:Disjoint (K\L) (K∩L) := Finset.disjoint_left.mpr
    (fun i h₁ h₂=>(Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).2)
  have h₂:Disjoint (L\K) (K∩L) := Finset.disjoint_left.mpr
    (fun i h₁ h₂=>(Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).1)
  have h₃:Disjoint (K\L) (L\K) := Finset.disjoint_left.mpr
    (fun i h₁ h₂=>(Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1)
  calc
    _ = shuffleSign (K\L) S*shuffleSign (K∩L) S*
        (shuffleSign (L\K) S*shuffleSign (K∩L) S) := by
      congr 1
      · rw [← shuffleSign_union_left _ _ _ h₁,← hK]
      · rw [← shuffleSign_union_left _ _ _ h₂,← hL]
    _ = shuffleSign (K\L) S*shuffleSign (L\K) S*
        (shuffleSign (K∩L) S*shuffleSign (K∩L) S) := by ring
    _ = _ := by rw [shuffleSign_sq,mul_one,shuffleSign_union_left _ _ _ h₃]

theorem shuffleSign_symmDiff_right {d:ℕ} (K S T:Finset (Fin d)) :
    shuffleSign K S*shuffleSign K T=shuffleSign K ((S\T)∪(T\S)) := by
  have hS:S=(S\T)∪(S∩T) := by ext i; simp <;> tauto
  have hT:T=(T\S)∪(S∩T) := by ext i; simp <;> tauto
  have h₁:Disjoint (S\T) (S∩T) := Finset.disjoint_left.mpr
    (fun i h₁ h₂=>(Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).2)
  have h₂:Disjoint (T\S) (S∩T) := Finset.disjoint_left.mpr
    (fun i h₁ h₂=>(Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).1)
  have h₃:Disjoint (S\T) (T\S) := Finset.disjoint_left.mpr
    (fun i h₁ h₂=>(Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1)
  calc
    _ = shuffleSign K (S\T)*shuffleSign K (S∩T)*
        (shuffleSign K (T\S)*shuffleSign K (S∩T)) := by
      congr 1
      · rw [← shuffleSign_union_right _ _ _ h₁,← hS]
      · rw [← shuffleSign_union_right _ _ _ h₂,← hT]
    _ = shuffleSign K (S\T)*shuffleSign K (T\S)*
        (shuffleSign K (S∩T)*shuffleSign K (S∩T)) := by ring
    _ = _ := by rw [shuffleSign_sq,mul_one,shuffleSign_union_right _ _ _ h₃]

/-- Both copies' internal removal signs cancel on doubly assigned
coordinates, leaving only stationary vs exchanged single occupancies. -/
theorem removalPairSigns_symmDiff {d:ℕ} (K L S T:Finset (Fin d)) :
    removalPairSign K S T*removalPairSign L S T =
      shuffleSign ((K\L)∪(L\K)) ((S\T)∪(T\S)) := by
  simp only [removalPairSign_shuffle]
  calc
    _ = (shuffleSign K S*shuffleSign L S)*(shuffleSign K T*shuffleSign L T) := by ring
    _ = _ := by rw [shuffleSign_symmDiff_left,shuffleSign_symmDiff_left,shuffleSign_symmDiff_right]

end YangEvenCuts
