import YangEvenCuts.WickOrderedAdjoint

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickOrderedAnn_append (L R:List (WickLabel d)) :
    wickOrderedAnn (L++R)=wickOrderedAnn R*wickOrderedAnn L := by
  induction L with
  | nil => simp [wickOrderedAnn]
  | cons a L ih => rw [List.cons_append,wickOrderedAnn,ih,wickOrderedAnn,mul_assoc]

theorem wickAnn_anti (a c:WickLabel d) :
    Reused.ann a*Reused.ann c= -(Reused.ann c*Reused.ann a) :=
  eq_neg_of_add_eq_zero_left ((Reused.car_ann (ι:=WickLabel d)).anti a c)

theorem wickOrderedAnn_perm_sign (L R:List (WickLabel d)) (h:L.Perm R) :
    ∃ σ:ℂ, (σ=1∨σ= -1) ∧ wickOrderedAnn L=σ • wickOrderedAnn R := by
  induction h with
  | nil => exact ⟨1,Or.inl rfl,by simp⟩
  | cons a h ih =>
    obtain ⟨σ,hσ,hh⟩:=ih
    refine ⟨σ,hσ,?_⟩
    rw [wickOrderedAnn,wickOrderedAnn,hh,smul_mul_assoc]
  | swap a c L =>
    refine ⟨-1,Or.inr rfl,?_⟩
    simp only [wickOrderedAnn,neg_one_smul,mul_assoc]
    rw [wickAnn_anti a c,mul_neg]
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨σ,hs,he⟩:=ih₁
    obtain ⟨τ,ht,hf⟩:=ih₂
    refine ⟨σ*τ,?_,by rw [he,hf,smul_smul]⟩
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num

theorem wickOrderedAnn_perm_norm (L R:List (WickLabel d)) (h:L.Perm R) (v:Reused.Fk (WickLabel d)) :
    ‖wickOrderedAnn L v‖=‖wickOrderedAnn R v‖ := by
  obtain ⟨σ,hσ,he⟩:=wickOrderedAnn_perm_sign L R h
  rw [he,LinearMap.smul_apply,norm_smul]
  rcases hσ with rfl|rfl <;> simp

theorem wickPartner_sorted_perm (I:Finset (WickLabel d)) :
    (I.sort.map (wickPartner d)).Perm (I.map (wickPartnerEquiv d).toEmbedding).sort := by
  classical
  have hn : (I.sort.map (wickPartner d)).Nodup:=
    (Finset.sort_nodup _ _).map (wickPartnerEquiv d).injective
  have he:(I.sort.map (wickPartner d)).toFinset=I.map (wickPartnerEquiv d).toEmbedding:=by
    ext i
    simp [List.mem_map,Finset.mem_map,wickPartnerEquiv]
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa [wickPartner_involutive] using ha
    · intro h
      exact ⟨wickPartner d i,h,wickPartner_involutive i⟩
  rw [←he]
  have hp:=Finset.sort_perm_toList (I.sort.map (wickPartner d)).toFinset (·≤·)
  exact ((hp.trans (List.toFinset_toList hn))).symm

set_option maxHeartbeats 1000000 in
theorem wickPartner_partialContract_norm {h a:ℕ} (I:DetIndex (d+d) h) (v:Form (d+d) (h+a)) :
    ‖wickOrderedAnn (I.val.sort.map (wickPartner d)) (gradeEmbed v)‖ =
      Real.sqrt (normSq (partialContract v (wickPartnerDet d h I))) := by
  have hh:=wickOrderedAnn_perm_norm _ _ (wickPartner_sorted_perm I.val) (gradeEmbed v)
  refine hh.trans ?_
  have he : I.val.map (wickPartnerEquiv d).toEmbedding = (wickPartnerDet d h I).val := rfl
  rw [he,wickOrderedAnn_partialContract (wickPartnerDet d h I) v]
  have hn:=gradeEmbed_norm (partialContract v (wickPartnerDet d h I))
  rw [←hn,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

end
end YangEvenCuts
