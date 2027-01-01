import YangEvenCuts.SubsetComplexPairLower
import YangEvenCuts.PhysicalAnnMass
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

def subsetCross (I:Finset (Fin (2*n))):Prop :=
    ∀ i:Fin n, ¬ (coord false i∈I ∧ coord true i∈I)

theorem subsetCross_partner (I S:Finset (Fin (2*n))) (hI:subsetCross I)
    (hd:Disjoint I S) (h:∃ K:Finset (Fin n),pairCoords K=I∪S)
    (b:Bool) (i:Fin n) (hi:coord b i∈I):coord (!b) i∈S:=by
  obtain ⟨K,hK⟩:=h
  have h1:coord b i∈pairCoords K:=by rw [hK]; exact Finset.mem_union_left _ hi
  have hk:= (coord_mem b i K).mp h1
  have h2:coord (!b) i∈pairCoords K:=(coord_mem (!b) i K).mpr hk
  rw [hK,Finset.mem_union] at h2
  rcases h2 with hh|hh
  · exfalso
    apply hI i
    cases b <;> simp_all
  · exact hh

theorem subsetCross_support_unique (I J S:Finset (Fin (2*n))) (hI:subsetCross I)
    (hdI:Disjoint I S) (hdJ:Disjoint J S)
    (h1:∃ K:Finset (Fin n),pairCoords K=I∪S) (h2:∃ K:Finset (Fin n),pairCoords K=J∪S)
    (hc:I.card=J.card):I=J:=by
  apply Finset.eq_of_subset_of_card_le _ hc.ge
  intro k hk
  obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
  have hs:=subsetCross_partner I S hI hdI h1 b i hk
  obtain ⟨K,hK⟩:=h2
  have hki:coord (!b) i∈pairCoords K:=by rw [hK]; exact Finset.mem_union_right _ hs
  have hkj:coord b i∈pairCoords K:=(coord_mem b i K).2 ((coord_mem (!b) i K).1 hki)
  rw [hK,Finset.mem_union] at hkj
  exact hkj.resolve_right (fun H=>Finset.disjoint_left.mp hdI hk H)

theorem subsetCross_ann_support (t:Fin n→ℝ) (j:ℕ) (I S:Finset (Fin (2*n)))
    (h:physicalOrderedAnn I.sort (subsetQ t j) S≠0):
    Disjoint I S ∧ ∃ K:Finset (Fin n),pairCoords K=I∪S:=by
  rw [physicalOrderedAnn_delta_coeff] at h
  split_ifs at h with hd
  · refine ⟨hd,?_⟩
    by_contra! hn
    rw [subsetQ_nonpaired _ _ _ hn,mul_zero] at h
    exact h rfl
  · exact False.elim (h rfl)

theorem subsetCross_ann_orthogonal (t:Fin n→ℝ) (j:ℕ) (I J:DetIndex (2*n) 2)
    (hI:subsetCross I.val) (hne:I≠J):
    Inner.inner ℂ (physicalOrderedAnn I.val.sort (subsetQ t j)) (physicalOrderedAnn J.val.sort (subsetQ t j))=0:=by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro S hS
  by_cases h:physicalOrderedAnn I.val.sort (subsetQ t j) S=0
  · simp [h]
  · by_cases h':physicalOrderedAnn J.val.sort (subsetQ t j) S=0
    · simp [h']
    · exfalso
      obtain ⟨hdI,h1⟩:=subsetCross_ann_support t j I.val S h
      obtain ⟨hdJ,h2⟩:=subsetCross_ann_support t j J.val S h'
      exact hne (Subtype.ext (subsetCross_support_unique I.val J.val S hI hdI hdJ h1 h2 (I.property.trans J.property.symm)))

theorem subsetCross_ann_norm (x:PlaneFock n) (I:Finset (Fin (2*n))):
    ‖physicalOrderedAnn I.sort x‖^2≤‖x‖^2:=by
  rw [physicalAnn_mass,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro S hS
  split_ifs
  · exact le_rfl
  · positivity

end YangEvenCuts
