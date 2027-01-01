import YangEvenCuts.WickCrudeBound

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

def FockDegreeGE (n:ℕ) (v:Reused.Fk (Fin d)) : Prop :=
  ∀ S:Finset (Fin d),S.card<n→v S=0

theorem FockDegreeGE_mono {n m:ℕ} (v:Reused.Fk (Fin d)) (h:m≤n) (hv:FockDegreeGE n v) :
    FockDegreeGE m v:=fun S hS=>hv S (hS.trans_le h)

theorem FockDegreeGE_smul {n:ℕ} (c:ℂ) (v:Reused.Fk (Fin d)) (h:FockDegreeGE n v) :
    FockDegreeGE n (c • v) := by
  intro S hS
  rw [PiLp.smul_apply,h S hS,smul_zero]

theorem FockDegreeGE_sum {ι:Type*} {n:ℕ} (S:Finset ι) (f:ι→Reused.Fk (Fin d)) (h:∀ i∈S,FockDegreeGE n (f i)) :
    FockDegreeGE n (∑ i∈S,f i) := by
  intro T hT
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi=>h i hi T hT

theorem physicalOrderedAnn_support_lower (I:Finset (Fin d)) (n:ℕ) (x:Reused.Fk (Fin d))
    (hx:FockDegreeGE n x) : FockDegreeGE (n-I.card) (physicalOrderedAnn I.sort x) := by
  intro S hS
  rw [physicalOrderedAnn_delta_coeff]
  by_cases hd:Disjoint I S
  · rw [if_pos hd,hx (I∪S) (by rw [Finset.card_union_of_disjoint hd]; omega),mul_zero]
  · rw [if_neg hd]

theorem physicalOrderedAnn_reverse_support_lower (I:Finset (Fin d)) (n:ℕ) (x:Reused.Fk (Fin d))
    (hx:FockDegreeGE n x) : FockDegreeGE (n-I.card) (physicalOrderedAnn I.sort.reverse x) := by
  obtain ⟨σ,_,he⟩:=physicalOrderedAnn_perm_sign I.sort.reverse I.sort (List.reverse_perm _)
  rw [he,LinearMap.smul_apply]
  exact FockDegreeGE_smul _ _ (physicalOrderedAnn_support_lower I n x hx)

theorem physicalOrderedCre_support_lower (I:Finset (Fin d)) (n:ℕ) (x:Reused.Fk (Fin d))
    (hx:FockDegreeGE n x) : FockDegreeGE n (star (physicalOrderedAnn I.sort) x) := by
  intro S hS
  rw [physicalOrderedAnn_star,physicalExteriorWord_sorted,wedgeFock_delta_left]
  by_cases hs:I⊆S
  · rw [if_pos hs,hx (S\I) (by have :=Finset.card_le_card (Finset.sdiff_subset : S\I⊆S); omega),mul_zero]
  · rw [if_neg hs]

theorem normalComponent_support_lower {h k:ℕ} (f:DetIndex d h×DetIndex d k→ℂ) (n:ℕ)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeGE n ξ) :
    FockDegreeGE (n-k) (normalComponent f ξ) := by
  rw [normalComponent,LinearMap.sum_apply]
  apply FockDegreeGE_sum
  intro P _
  rw [LinearMap.smul_apply,normalBlockOp,mul_apply_eq_comp]
  apply FockDegreeGE_smul
  apply physicalOrderedCre_support_lower
  simpa only [P.2.property] using physicalOrderedAnn_reverse_support_lower P.2.val n ξ hξ

theorem wickFock_normal_support_upper {a:ℕ} (n:ℕ) (v:Form (d+d) a)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE n ξ) :
    FockDegreeLE (n+a) (wickFock 0 (gradeEmbed v) ξ) := by
  rw [wickFock_normal_decomp,LinearMap.sum_apply]
  apply FockDegreeLE_sum
  intro h _
  exact FockDegreeLE_mono _ (by have :=h.isLt; omega) (normalComponent_support _ n ξ hξ)

theorem wickFock_normal_support_lower {a:ℕ} (n:ℕ) (v:Form (d+d) a)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeGE n ξ) :
    FockDegreeGE (n-a) (wickFock 0 (gradeEmbed v) ξ) := by
  rw [wickFock_normal_decomp,LinearMap.sum_apply]
  apply FockDegreeGE_sum
  intro h _
  exact FockDegreeGE_mono _ (by omega) (normalComponent_support_lower _ n ξ hξ)

theorem wickFock_support_upper (b:ℝ) {a:ℕ} (n:ℕ) (v:Form (d+d) a)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE n ξ) :
    FockDegreeLE (n+a) (wickFock b (gradeEmbed v) ξ) := by
  rw [wickCovariance_exp,wickCovExp_truncate,map_sum,LinearMap.sum_apply]
  apply FockDegreeLE_sum
  intro j _
  obtain ⟨w,hw⟩:=wickOmegaScaled_powers_grade b v j
  rw [hw,map_smul,LinearMap.smul_apply]
  exact FockDegreeLE_smul _ _ (FockDegreeLE_mono _ (by omega) (wickFock_normal_support_upper n w ξ hξ))

theorem wickFock_support_lower (b:ℝ) {a:ℕ} (n:ℕ) (v:Form (d+d) a)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeGE n ξ) :
    FockDegreeGE (n-a) (wickFock b (gradeEmbed v) ξ) := by
  rw [wickCovariance_exp,wickCovExp_truncate,map_sum,LinearMap.sum_apply]
  apply FockDegreeGE_sum
  intro j _
  obtain ⟨w,hw⟩:=wickOmegaScaled_powers_grade b v j
  rw [hw,map_smul,LinearMap.smul_apply]
  exact FockDegreeGE_smul _ _ (FockDegreeGE_mono _ (by omega) (wickFock_normal_support_lower n w ξ hξ))

end
end YangEvenCuts
