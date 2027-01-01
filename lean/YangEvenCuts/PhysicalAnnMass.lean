import YangEvenCuts.PhysicalOrderedAnn

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem physicalAnn_mass (I:Finset (Fin d)) (v:Reused.Fk (Fin d)) :
    ‖physicalOrderedAnn I.sort v‖^2 =
      ∑ S:Finset (Fin d),if I⊆S then ‖v S‖^2 else 0 := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  have he (J:Finset (Fin d)) :
      ‖physicalOrderedAnn I.sort v J‖^2=if Disjoint I J then ‖v (I∪J)‖^2 else 0 := by
    rw [physicalOrderedAnn_delta_coeff]
    split_ifs <;> simp [norm_mul,shuffle_norm]
  simp only [he]
  rw [←Finset.sum_filter,←Finset.sum_filter]
  refine Finset.sum_bij (fun J _=>I∪J) ?_ ?_ ?_ ?_
  · intro J hJ
    simp [Finset.subset_union_left]
  · intro J hJ K hK he
    have hdJ:Disjoint I J:=by simpa using hJ
    have hdK:Disjoint I K:=by simpa using hK
    have hh:=congrArg (fun S:Finset (Fin d)=>S\I) he
    simpa [Finset.union_sdiff_cancel_left hdJ,Finset.union_sdiff_cancel_left hdK] using hh
  · intro S hS
    have hsub:I⊆S:=by simpa using hS
    exact ⟨S\I,by simp [Finset.disjoint_sdiff],Finset.union_sdiff_of_subset hsub⟩
  · intro J hJ
    rfl

theorem physicalAnn_family_mass (h:ℕ) (v:Reused.Fk (Fin d)) :
    (∑ I:DetIndex d h,‖physicalOrderedAnn I.val.sort v‖^2)=
      ∑ S:Finset (Fin d),(S.card.choose h:ℝ)*‖v S‖^2 := by
  classical
  simp only [physicalAnn_mass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  congr 1
  exact_mod_cast (show (Finset.univ.filter (fun I:DetIndex d h=>I.val⊆S)).card=S.card.choose h from by
    rw [←Finset.card_powersetCard]
    apply Finset.card_bij (fun I _=>I.val)
    · intro I hI
      exact Finset.mem_powersetCard.mpr ⟨by simpa using hI,I.property⟩
    · intro I _ J _ e; exact Subtype.ext e
    · intro T hT
      have ht:=Finset.mem_powersetCard.mp hT
      exact ⟨⟨T,ht.2⟩,by simpa using ht.1,rfl⟩)

def FockDegreeLE (n:ℕ) (v:Reused.Fk (Fin d)) : Prop :=
  ∀ S:Finset (Fin d),n<S.card→v S=0

theorem physicalAnn_band_mass (h n:ℕ) (v:Reused.Fk (Fin d)) (hv:FockDegreeLE n v) :
    (∑ I:DetIndex d h,‖physicalOrderedAnn I.val.sort v‖^2)≤(n.choose h:ℝ)*‖v‖^2 := by
  rw [physicalAnn_family_mass,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases hS:S.card≤n
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose h hS) (by positivity)
  · rw [hv S (by omega),norm_zero,zero_pow (by norm_num : 2≠0),mul_zero,mul_zero]

end
end YangEvenCuts
