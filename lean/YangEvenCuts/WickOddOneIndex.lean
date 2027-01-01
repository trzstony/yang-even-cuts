import YangEvenCuts.WickExpectationProduct
import YangEvenCuts.WickOddCost

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickInverseTerm (b:ℝ) (a:ℕ) (v u:Reused.Fk (WickLabel d))
    (K:Finset (WickLabel d)) : WickOp d :=
    wickClosedWeight (-1) b a K •
        (wickFock b (wickLeftResidual K v)*wickFock b (wickRightResidual K u))

/-- A single-contraction correction with excessive loss vanishes. -/
theorem wickInverseTerm_excess (b:ℝ) {a:ℕ} (v u:Form (d+d) a) (K:Finset (WickLabel d))
    (hk:a<K.card) : wickInverseTerm b a (gradeEmbed v) (gradeEmbed u) K=0 := by
  unfold wickInverseTerm wickLeftResidual
  rw [wickOrderedAnn_excess_zero K v hk,map_zero,zero_mul,smul_zero]

theorem wickInverseTerm_group (b:ℝ) {a:ℕ} (v u:Form (d+d) a) :
    (∑ K∈Finset.univ.erase (∅:Finset (WickLabel d)),wickInverseTerm b a (gradeEmbed v) (gradeEmbed u) K)=
      ∑ h∈Finset.Icc 1 a,∑ K:DetIndex (d+d) h,wickInverseTerm b a (gradeEmbed v) (gradeEmbed u) K.val := by
  classical
  let F:=wickInverseTerm b a (gradeEmbed v) (gradeEmbed u)
  let S:Finset (Finset (WickLabel d)):=(Finset.univ.erase ∅).filter (fun K=>K.card≤a)
  have he:(∑ K∈Finset.univ.erase (∅:Finset (WickLabel d)),F K)=∑ K∈S,F K:=by
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro K _
    by_cases hk:K.card≤a
    · simp [hk]
    · rw [if_neg hk]
      exact wickInverseTerm_excess b v u K (by omega)
  change _=∑ h∈Finset.Icc 1 a,∑ K:DetIndex (d+d) h,F K.val
  rw [he,←Finset.sum_coe_sort (Finset.Icc 1 a) (fun h=>∑ K:DetIndex (d+d) h,F K.val)]
  have hsig:(∑ x:(Σ h:{h:ℕ // h∈Finset.Icc 1 a},DetIndex (d+d) h.val),F x.2.val)=∑ h:{h:ℕ // h∈Finset.Icc 1 a},∑ K:DetIndex (d+d) h.val,F K.val:=by rw [Fintype.sum_sigma]
  rw [←hsig]
  symm
  apply Finset.sum_bij (fun x _=>(x.2:Finset (WickLabel d)))
  · rintro ⟨h,K⟩ _
    have hh:=Finset.mem_Icc.mp h.property
    have hk:=K.property
    simp only [S,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true]
    exact ⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)),by omega⟩
  · rintro ⟨h,K⟩ _ ⟨l,U⟩ _ hKU
    have hh:h=l:=Subtype.ext (by rw [←K.property,←U.property,hKU])
    subst l
    have he:K=U:=Subtype.ext hKU
    subst U
    rfl
  · intro K hK
    simp only [S,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true] at hK
    exact ⟨⟨⟨K.card,Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hK.1),hK.2⟩⟩,⟨K,rfl⟩⟩,Finset.mem_univ _,rfl⟩
  · intro x _
    rfl

theorem wickInverseTerm_expect_bound (b B:ℝ) {a J L:ℕ} (hB:0<B) (hJ:1≤J)
    (ξ:Reused.Fk (Fin d)) (v u:Form (d+d) a) (K:Finset (WickLabel d))
    (hK:K.card≤a) (hk:a-K.card≤L)
    (hprev:∀ k≤L,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤wickT B J k*‖gradeEmbed w‖) :
    ‖wickExpectation ξ (wickInverseTerm b a (gradeEmbed v) (gradeEmbed u) K)‖≤
      (wickT B J (a-K.card))^2*(‖wickClosedWeight (-1) b a K‖*
        ‖wickLeftResidual K (gradeEmbed v)‖*‖wickRightResidual K (gradeEmbed u)‖) := by
  obtain ⟨x,hx⟩:=wickOrderedAnn_grade K v hK
  obtain ⟨y,hy⟩:=wickPartner_grade K u hK
  have hx':wickLeftResidual K (gradeEmbed v)=gradeEmbed x:=hx
  have hy':wickRightResidual K (gradeEmbed u)=gradeEmbed y:=hy
  unfold wickInverseTerm
  rw [hx',hy',map_smul,smul_eq_mul,norm_mul]
  calc
    _ ≤ ‖wickClosedWeight (-1) b a K‖*(wickT B J (a-K.card)*wickT B J (a-K.card)*‖gradeEmbed x‖*‖gradeEmbed y‖):=
      mul_le_mul_of_nonneg_left (wickPrev_product_expect b B hk hk ξ x y hprev hB hJ) (norm_nonneg _)
    _ = _:=by ring

end
end YangEvenCuts
