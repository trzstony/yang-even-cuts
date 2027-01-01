import YangEvenCuts.ComplexRotationReturn
import YangEvenCuts.EnvelopeTopPairing
import YangEvenCuts.WickContractionCost

namespace YangEvenCuts
open scoped BigOperators

noncomputable def remainingGram {d h a:ℕ} (f:Form d (h+a)) (I J:DetIndex d a) : ℂ :=
  ∑ K:DetIndex d h,cutCoeff f K I*star (cutCoeff f K J)

noncomputable def remainingPurity {d h a:ℕ} (f:Form d (h+a)) : ℝ :=
  ∑ I:DetIndex d a,∑ J:DetIndex d a,‖remainingGram f I J‖^2

theorem complexContractionVec_constant_coeff {d h a:ℕ} (u:ℝ) (f:Form d (h+a))
    (I J:DetIndex d a) :
    complexContractionVec (fun _=>u) (gradeEmbed f) (I.val,J.val)=
      ((u/dilationG u:ℝ):ℂ)^h*((dilationG u)⁻¹:ℝ)^a*remainingGram f I J := by
  unfold complexContractionVec
  rw [copyContraction_weighted_grade_apply _ _ _ _ (h+a)
    (fun S hS=>by simp [gradeEmbed_at,hS])]
  have he : (fun i:Fin d=>u*(exchangeRootB (fun _=>u) i)^2)=fun _=>u/dilationG u:=by
    funext i
    rw [exchangeRootB_sq]
    simp [exchangeB,div_eq_mul_inv]
  rw [he]
  rw [show exchangeRootB (fun _:Fin d=>u)=(fun _=>Real.sqrt (dilationG u)⁻¹) by rfl, fockWeight_const,fockWeight_const,I.property,J.property]
  have hroot:((Real.sqrt (dilationG u)⁻¹:ℝ):ℂ)^a*
      ((Real.sqrt (dilationG u)⁻¹:ℝ):ℂ)^a=(((dilationG u)⁻¹:ℝ):ℂ)^a:=by
    rw [← mul_pow,← sq,← Complex.ofReal_pow,Real.sq_sqrt (inv_nonneg.mpr (dilationG_pos u).le)]
  rw [hroot]
  have hsum : (∑ K:Finset (Fin d),if Disjoint K I.val ∧ Disjoint K J.val ∧ K.card+a=h+a then
      fockWeight (fun _=>u/dilationG u) K*removalPairSign K I.val J.val*
        gradeEmbed f (K∪I.val)*conjFock (gradeEmbed f) (K∪J.val) else 0)=
      (((u/dilationG u:ℝ):ℂ)^h)*remainingGram f I J := by
    let P:=fun K:Finset (Fin d)=>K.card=h
    let term:=fun K:Finset (Fin d)=>if Disjoint K I.val ∧ Disjoint K J.val ∧ K.card+a=h+a then
      fockWeight (fun _=>u/dilationG u) K*removalPairSign K I.val J.val*
        gradeEmbed f (K∪I.val)*conjFock (gradeEmbed f) (K∪J.val) else 0
    change (∑ K,term K)=_
    rw [← Fintype.sum_subtype_add_sum_subtype P term]
    have hz : (∑ K : {K:Finset (Fin d)//¬P K},term K.val)=0:=by
      apply Finset.sum_eq_zero
      intro K _
      unfold term
      rw [if_neg (fun hK=>K.property (by unfold P; omega))]
    rw [hz,add_zero]
    unfold remainingGram
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro K _
    unfold term cutCoeff
    by_cases hI:Disjoint K.val I.val <;> by_cases hJ:Disjoint K.val J.val
    · have hK:K.val.card=h:=K.property
      rw [if_pos ⟨hI,hJ,by omega⟩,dif_pos hI,dif_pos hJ,fockWeight_const,hK,
        removalPairSign_shuffle,gradeEmbed_at,dif_pos (by rw [Finset.card_union_of_disjoint hI,hK,I.property])]
      change _ * star (gradeEmbed f (K.val∪J.val))=_
      rw [gradeEmbed_at,dif_pos (by rw [Finset.card_union_of_disjoint hJ,hK,J.property]),star_mul]
      have hsign:star (shuffleSign K.val J.val)=shuffleSign K.val J.val:=by
        rw [shuffleSign_prod_sg,star_prod]
        simp [Complex.star_def,Reused.conj_sg]
      rw [hsign]
      unfold cutUnion
      ring
    · simp [hI,hJ]
    · simp [hI,hJ]
    · simp [hI,hJ]
  rw [hsum]
  push_cast
  ring

end YangEvenCuts
