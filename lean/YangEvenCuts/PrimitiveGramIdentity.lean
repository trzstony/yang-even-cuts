import YangEvenCuts.PrimitiveGramPowers
import YangEvenCuts.RotationGramCoeff

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d q:ℕ}

theorem primitiveGramPower_exp_at (f:Form d q) (j:ℕ) (hj:j≤q) (S T:DetIndex d j) :
    primitiveGramPower f j (S.val,T.val)=
      IsNilpotent.exp (primitiveC d) (tensorVec (gradeEmbed f) (conjFock (gradeEmbed f))) (S.val,T.val) := by
  let X:=tensorVec (gradeEmbed f) (conjFock (gradeEmbed f))
  obtain ⟨N,hN⟩:=copyContraction_nilpotent (fun _ :Fin d=>1)
  have hm:(primitiveC d)^(N+q+1)=0:=by
    rw [show N+q+1=N+(q+1) by omega,pow_add,show primitiveC d^N=0 from hN,zero_mul]
  rw [IsNilpotent.exp_eq_sum hm,LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  rw [Finset.sum_eq_single (q-j)]
  · rw [primitiveGramPower,LinearMap.smul_apply,← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_inv, Rat.cast_natCast]
  · intro k hk hne
    simp only [LinearMap.smul_apply,PiLp.smul_apply]
    by_cases hkq:k≤q
    · have hlev:=primitiveC_pow_level X q k (tensorGrade_level f) hkq
      have hcard:¬(S.val.card=q-k ∧ T.val.card=q-k):=by
        rw [S.property,T.property]
        omega
      rw [hlev _ _ hcard,smul_zero]
    · rw [primitiveC_pow_zero_of_gt X q k (tensorGrade_level f) (by omega)]
      simp
  · intro hn
    exfalso
    apply hn
    exact Finset.mem_range.mpr (by omega)

theorem primitiveGramPower_at (f:Form d q) (j:ℕ) (hj:j≤q) (I J:DetIndex d j) :
    primitiveGramPower f j (I.val,J.val)=remainingGram (regrade (show q=q-j+j by omega) f) I J := by
  rw [primitiveGramPower_exp_at f j hj I J]
  unfold primitiveC
  rw [copyContraction_exp_apply]
  let P:=fun K:Finset (Fin d)=>K.card=q-j
  let term:=fun K:Finset (Fin d)=>if Disjoint K I.val ∧ Disjoint K J.val then
    fockWeight (fun _=>1) K*removalPairSign K I.val J.val*
      tensorVec (gradeEmbed f) (conjFock (gradeEmbed f)) (K∪I.val,K∪J.val) else 0
  change (∑ K,term K)=_
  rw [← Fintype.sum_subtype_add_sum_subtype P term]
  have hz:(∑ K:{K:Finset (Fin d)//¬P K},term K.val)=0:=by
    apply Finset.sum_eq_zero
    intro K _
    unfold term
    split_ifs with h
    · change _ * (gradeEmbed f (K.val∪I.val)*conjFock (gradeEmbed f) (K.val∪J.val))=0
      have he:(K.val∪I.val).card≠q:=by
        rw [Finset.card_union_of_disjoint h.1,I.property]
        intro hh
        apply K.property
        unfold P
        omega
      rw [gradeEmbed_support _ _ he,zero_mul,mul_zero]
    · rfl
  rw [hz,add_zero]
  unfold remainingGram
  apply Finset.sum_congr rfl
  intro K _
  unfold term cutCoeff
  by_cases hI:Disjoint K.val I.val <;> by_cases hJ:Disjoint K.val J.val
  · have hK:K.val.card=q-j:=K.property
    rw [if_pos ⟨hI,hJ⟩,dif_pos hI,dif_pos hJ,fockWeight_const,Complex.ofReal_one,one_pow,one_mul,
      removalPairSign_shuffle]
    change _*(gradeEmbed f (K.val∪I.val)*star (gradeEmbed f (K.val∪J.val)))=_
    rw [gradeEmbed_at,dif_pos (by rw [Finset.card_union_of_disjoint hI,hK,I.property]; omega),
      gradeEmbed_at,dif_pos (by rw [Finset.card_union_of_disjoint hJ,hK,J.property]; omega),star_mul]
    have hsign:star (shuffleSign K.val J.val)=shuffleSign K.val J.val:=by
      rw [shuffleSign_prod_sg,star_prod]
      simp [Complex.star_def,Reused.conj_sg]
    rw [hsign]
    unfold cutUnion
    rw [regrade_apply_wedge,regrade_apply_wedge]
    ring
  · simp [hI,hJ]
  · simp [hI,hJ]
  · simp [hI,hJ]

theorem primitiveGramPower_normSq (f:Form d q) (j:ℕ) (hj:j≤q) :
    ‖primitiveGramPower f j‖^2=contractionSectorPurity f j := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  unfold contractionSectorPurity
  rw [dif_pos hj]
  let P:=fun K:Finset (Fin d)=>K.card=j
  let x:=primitiveGramPower f j
  have hx:=primitiveGramPower_level f j hj
  change (∑ S:Finset (Fin d),∑ T:Finset (Fin d),‖x (S,T)‖^2)=_
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun S=>∑ T:Finset (Fin d),‖x (S,T)‖^2)]
  have hz:(∑ S:{S:Finset (Fin d)//¬P S},∑ T:Finset (Fin d),‖x (S.val,T)‖^2)=0:=by
    apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro T _
    rw [hx _ _ (fun h=>S.property h.1),norm_zero,zero_pow (by decide)]
  rw [hz,add_zero]
  unfold remainingPurity
  apply Finset.sum_congr rfl
  intro S _
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun T=>‖x (S.val,T)‖^2)]
  have hz':(∑ T:{T:Finset (Fin d)//¬P T},‖x (S.val,T.val)‖^2)=0:=by
    apply Finset.sum_eq_zero
    intro T _
    rw [hx _ _ (fun h=>T.property h.2),norm_zero,zero_pow (by decide)]
  rw [hz',add_zero]
  apply Finset.sum_congr rfl
  intro T _
  rw [show x (S.val,T.val)=_ from primitiveGramPower_at f j hj S T]

end
end YangEvenCuts
