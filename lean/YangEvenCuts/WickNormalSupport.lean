import YangEvenCuts.WickNormalComponent

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem FockDegreeLE_zero (n:ℕ) : FockDegreeLE n (0:Reused.Fk (Fin d)):=by intro S _; rfl

theorem FockDegreeLE_smul {n:ℕ} (c:ℂ) (v:Reused.Fk (Fin d)) (h:FockDegreeLE n v) :
    FockDegreeLE n (c • v) := by
  intro S hS
  rw [PiLp.smul_apply,h S hS,smul_zero]

theorem FockDegreeLE_sum {ι:Type*} {n:ℕ} (T:Finset ι) (f:ι→Reused.Fk (Fin d)) (h:∀ i∈T,FockDegreeLE n (f i)) :
    FockDegreeLE n (∑ i∈T,f i) := by
  intro S hS
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero (fun i hi=>h i hi S hS)

theorem FockDegreeLE_mono {n m:ℕ} (v:Reused.Fk (Fin d)) (h:n≤m) (hv:FockDegreeLE n v) :
    FockDegreeLE m v := fun S hS=>hv S (h.trans_lt hS)

theorem physicalOrderedAnn_support (I:Finset (Fin d)) (n:ℕ) (v:Reused.Fk (Fin d)) (hv:FockDegreeLE n v) :
    FockDegreeLE n (physicalOrderedAnn I.sort v) := by
  intro S hS
  rw [physicalOrderedAnn_delta_coeff]
  by_cases hd:Disjoint I S
  · rw [if_pos hd,hv (I∪S) (by rw [Finset.card_union_of_disjoint hd]; omega),mul_zero]
  · rw [if_neg hd]

theorem physicalOrderedAnn_reverse_support (I:Finset (Fin d)) (n:ℕ) (v:Reused.Fk (Fin d)) (hv:FockDegreeLE n v) :
    FockDegreeLE n (physicalOrderedAnn I.sort.reverse v) := by
  obtain ⟨σ,hσ,he⟩:=physicalOrderedAnn_perm_sign I.sort.reverse I.sort (List.reverse_perm _)
  rw [he,LinearMap.smul_apply]
  exact FockDegreeLE_smul _ _ (physicalOrderedAnn_support I n v hv)

theorem physicalOrderedCre_support (I:Finset (Fin d)) (n:ℕ) (v:Reused.Fk (Fin d)) (hv:FockDegreeLE n v) :
    FockDegreeLE (n+I.card) (star (physicalOrderedAnn I.sort) v) := by
  intro S hS
  rw [physicalOrderedAnn_star,physicalExteriorWord_sorted,wedgeFock_delta_left]
  by_cases hs:I⊆S
  · rw [if_pos hs,hv (S\I) (by rw [Finset.card_sdiff_of_subset hs]; omega),mul_zero]
  · rw [if_neg hs]

theorem normalBlock_support (I K:Finset (Fin d)) (n:ℕ) (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE n ξ) :
    FockDegreeLE (n+I.card) (normalBlockOp I K ξ) := by
  rw [normalBlockOp,mul_apply_eq_comp]
  exact physicalOrderedCre_support I n _ (physicalOrderedAnn_reverse_support K n ξ hξ)

theorem normalComponent_support {h k:ℕ} (f:DetIndex d h×DetIndex d k→ℂ) (n:ℕ)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE n ξ) :
    FockDegreeLE (n+h) (normalComponent f ξ) := by
  rw [normalComponent,LinearMap.sum_apply]
  apply FockDegreeLE_sum
  intro P _
  rw [LinearMap.smul_apply]
  apply FockDegreeLE_smul
  simpa only [P.1.property] using normalBlock_support P.1.val P.2.val n ξ hξ

theorem normalComponent_band_bound {h k:ℕ} (n:ℕ) (f:DetIndex d h×DetIndex d k→ℂ)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE n ξ) :
    ‖normalComponent f ξ‖≤Real.sqrt (∑ P,‖f P‖^2)*
      Real.sqrt (((n+h).choose h:ℝ)*(n.choose k:ℝ))*‖ξ‖ :=
  normalComponent_band h k n f ξ hξ (normalComponent_support f n ξ hξ)

end
end YangEvenCuts
