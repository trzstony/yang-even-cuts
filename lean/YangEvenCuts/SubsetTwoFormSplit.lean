import YangEvenCuts.SubsetCrossLower
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 700000
variable {n:ℕ}
noncomputable local instance (I:Finset (Fin (2*n))) : Decidable (subsetCross I) := Classical.propDecidable _

def subsetPairIdx (i:Fin n):DetIndex (2*n) 2:=pairIndex (singletonIndex i)

theorem subsetPairIdx_injective:Function.Injective (subsetPairIdx (n:=n)):=by
  intro i j h
  exact singletonIndex_injective n (pairIndex_injective n 1 h)

theorem subsetCross_iff (I:DetIndex (2*n) 2):
    subsetCross I.val ↔ ∀ i:Fin n,subsetPairIdx i≠I:=by
  constructor
  · intro h i hi
    apply h i
    rw [←hi]
    change coord false i∈pairCoords {i} ∧ coord true i∈pairCoords {i}
    simp only [coord_mem,Finset.mem_singleton, and_self]
  · intro h i hi
    apply h i
    apply Subtype.ext
    change pairCoords {i}=I.val
    rw [subsetPairCoords_singleton]
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hi.1
      · exact hi.2
    · rw [I.property,Finset.card_pair (even_ne_odd i i)]

theorem subsetComplexPairForm_coeff (z:Fin n→ℂ) (I:DetIndex (2*n) 2):
    subsetComplexPairForm z I=∑ i,if subsetPairIdx i=I then z i else 0:=by
  unfold subsetComplexPairForm subsetPairIdx
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Pi.smul_apply,standard_pair_coeff]
  split_ifs <;> simp

theorem subsetComplexPairForm_at (z:Fin n→ℂ) (i:Fin n):
    subsetComplexPairForm z (subsetPairIdx i)=z i:=by
  rw [subsetComplexPairForm_coeff,Finset.sum_eq_single i]
  · simp
  · intro k hk hki
    rw [ite_eq_right (fun H=>hki (subsetPairIdx_injective H))]
  · simp

theorem subsetTwoForm_split (w:Form (2*n) 2):
    w=subsetComplexPairForm (fun i=>w (subsetPairIdx i))+subsetCrossForm w:=by
  classical
  funext I
  rw [Pi.add_apply]
  by_cases h:subsetCross I.val
  · have hh:= (subsetCross_iff I).mp h
    rw [subsetComplexPairForm_coeff,show subsetCrossForm w I=w I from if_pos h]
    simp [hh]
  · have hh:∃ i,subsetPairIdx i=I:=by
      by_contra! H
      exact h ((subsetCross_iff I).mpr H)
    obtain ⟨i,rfl⟩:=hh
    rw [subsetComplexPairForm_at,show subsetCrossForm w (subsetPairIdx i)=0 from if_neg h,add_zero]

theorem subsetTwoForm_pair_norm (w:Form (2*n) 2):
    ∑ i:Fin n,‖w (subsetPairIdx i)‖^2≤normSq w:=by
  classical
  unfold normSq
  calc
    _=∑ I∈(Finset.univ:Finset (Fin n)).image subsetPairIdx,‖w I‖^2:=by
      rw [Finset.sum_image (fun a _ b _ h=>subsetPairIdx_injective h)]
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>sq_nonneg _)

theorem subsetTwoForm_cross_norm (w:Form (2*n) 2):
    normSq (subsetCrossForm w)≤normSq w:=by
  classical
  unfold normSq
  apply Finset.sum_le_sum
  intro I hI
  unfold subsetCrossForm
  split_ifs
  · exact le_rfl
  · simp

theorem subsetTwoForm_inner (w:Form (2*n) 2) (b:Fin n→ℝ):
    inner w (inversePairForm b)=∑ i:Fin n,star (w (subsetPairIdx i))*(b i:ℂ):=by
  classical
  unfold inner
  simp_rw [inversePairForm_coeff,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  change (∑ I:DetIndex (2*n) 2,star (w I)*(if subsetPairIdx i=I then (b i:ℂ) else 0))=_
  rw [Finset.sum_eq_single (subsetPairIdx i)]
  · simp
  · intro I hI hne; simp [Ne.symm hne]
  · simp

end YangEvenCuts
