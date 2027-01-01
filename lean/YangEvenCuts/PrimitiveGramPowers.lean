import YangEvenCuts.PrimitiveMatrixCAR

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d q:ℕ}

theorem primitiveC_zero_level (x:CopyFock (Fin d)) (hx:MatrixLevel 0 x) :
    primitiveC d x=0 := by
  ext P
  obtain ⟨S,T⟩:=P
  rw [primitiveC_sum,LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  change _=0
  apply Finset.sum_eq_zero
  intro i _
  rw [copyAnn_apply]
  split_ifs with hi
  · have hn:¬((insert i S).card=0 ∧ (insert i T).card=0):=by
      rw [Finset.card_insert_of_notMem hi.1,Finset.card_insert_of_notMem hi.2]
      omega
    rw [hx _ _ hn,mul_zero]
  · rfl

theorem primitiveC_pow_level (x:CopyFock (Fin d)) (q k:ℕ) (hx:MatrixLevel q x) (hk:k≤q) :
    MatrixLevel (q-k) ((primitiveC d^k) x) := by
  induction k with
  | zero => simpa only [pow_zero,one_apply_eq_self,Nat.sub_zero] using hx
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    have hh:=ih (by omega)
    have hq:q-k=(q-(k+1))+1:=by omega
    rw [hq] at hh
    exact primitiveC_level _ _ hh

theorem primitiveC_pow_zero_of_gt (x:CopyFock (Fin d)) (q k:ℕ) (hx:MatrixLevel q x) (hk:q<k) :
    (primitiveC d^k) x=0 := by
  obtain ⟨l,hl⟩:=Nat.exists_eq_add_of_le (show q+1≤k by omega)
  rw [show k=l+(q+1) by omega,pow_add,mul_apply_eq_comp,pow_succ',mul_apply_eq_comp]
  have h0:=primitiveC_pow_level x q q hx le_rfl
  rw [Nat.sub_self] at h0
  rw [primitiveC_zero_level _ h0,map_zero]

theorem tensorGrade_level (f:Form d q) : MatrixLevel q (tensorVec (gradeEmbed f) (conjFock (gradeEmbed f))) := by
  intro S T h
  change gradeEmbed f S*star (gradeEmbed f T)=0
  by_cases hs:S.card=q
  · have ht:T.card≠q:=fun he=>h ⟨hs,he⟩
    rw [gradeEmbed_support _ _ ht,star_zero,mul_zero]
  · rw [gradeEmbed_support _ _ hs,zero_mul]

noncomputable def primitiveGramPower (f:Form d q) (j:ℕ) : CopyFock (Fin d) :=
  ((q-j).factorial:ℂ)⁻¹ • ((primitiveC d^(q-j)) (tensorVec (gradeEmbed f) (conjFock (gradeEmbed f))))

theorem primitiveGramPower_level (f:Form d q) (j:ℕ) (hj:j≤q) :
    MatrixLevel j (primitiveGramPower f j) := by
  have h:=primitiveC_pow_level _ q (q-j) (tensorGrade_level f) (by omega)
  rw [show q-(q-j)=j by omega] at h
  intro S T hST
  rw [primitiveGramPower,PiLp.smul_apply,h S T hST,smul_zero]

theorem primitiveGramPower_lower (f:Form d q) (j:ℕ) (hj:j<q) :
    primitiveC d (primitiveGramPower f (j+1))=((q-j:ℕ):ℂ) • primitiveGramPower f j := by
  unfold primitiveGramPower
  rw [map_smul,← mul_apply_eq_comp,← pow_succ',show q-(j+1)+1=q-j by omega,smul_smul]
  congr 1
  rw [show q-j=(q-(j+1))+1 by omega,Nat.factorial_succ,Nat.cast_mul]
  field_simp [Nat.factorial_ne_zero]

end
end YangEvenCuts
