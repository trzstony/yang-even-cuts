import YangEvenCuts.WickOddOneIndex

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickInverseTerm_group_mixed (b:ℝ) {a c:ℕ} (v:Form (d+d) a) (u:Form (d+d) c) :
    (∑ K∈Finset.univ.erase (∅:Finset (WickLabel d)),wickInverseTerm b a (gradeEmbed v) (gradeEmbed u) K)=
      ∑ h∈Finset.Icc 1 (min a c),∑ K:DetIndex (d+d) h,wickInverseTerm b a (gradeEmbed v) (gradeEmbed u) K.val := by
  classical
  let F:=wickInverseTerm b a (gradeEmbed v) (gradeEmbed u)
  let S:Finset (Finset (WickLabel d)):=(Finset.univ.erase ∅).filter (fun K=>K.card≤min a c)
  have he:(∑ K∈Finset.univ.erase (∅:Finset (WickLabel d)),F K)=∑ K∈S,F K:=by
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro K _
    by_cases hk:K.card≤min a c
    · simp [hk]
    · rw [if_neg hk]
      by_cases hka:K.card≤a
      · unfold F wickInverseTerm wickRightResidual
        rw [wickPartner_excess_zero K u (by omega),map_zero,mul_zero,smul_zero]
      · unfold F wickInverseTerm wickLeftResidual
        rw [wickOrderedAnn_excess_zero K v (by omega),map_zero,zero_mul,smul_zero]
  change _=∑ h∈Finset.Icc 1 (min a c),∑ K:DetIndex (d+d) h,F K.val
  rw [he,←Finset.sum_coe_sort (Finset.Icc 1 (min a c)) (fun h=>∑ K:DetIndex (d+d) h,F K.val)]
  have hsig:(∑ x:(Σ h:{h:ℕ // h∈Finset.Icc 1 (min a c)},DetIndex (d+d) h.val),F x.2.val)=∑ h:{h:ℕ // h∈Finset.Icc 1 (min a c)},∑ K:DetIndex (d+d) h.val,F K.val:=by rw [Fintype.sum_sigma]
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

end
end YangEvenCuts
