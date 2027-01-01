import YangEvenCuts.HodgePairCreation
import YangEvenCuts.MajoranaSmallAngleEndpoint

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

/-- Matrix lowering and raising, represented as coefficient arrays on
the ordinary tensor of two exterior algebras. -/
noncomputable def primitiveC (d:ℕ) : CopyOp (Fin d) := copyContraction (fun _=>1)
noncomputable def primitiveU (d:ℕ) : CopyOp (Fin d) := copyCreation (fun _=>1)

theorem primitiveC_sum : primitiveC d=∑ i:Fin d,copyAnn i := by
  unfold primitiveC copyContraction
  simp
theorem primitiveU_sum : primitiveU d=∑ i:Fin d,copyCre i := by
  unfold primitiveU
  rw [copyCreation_sum]
  simp
theorem primitiveC_star : star (primitiveC d)=primitiveU d:=rfl

theorem primitive_commutator_diag :
    primitiveC d*primitiveU d-primitiveU d*primitiveC d=
      ∑ i:Fin d,(copyAnn i*copyCre i-copyCre i*copyAnn i) := by
  rw [primitiveC_sum,primitiveU_sum]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun j i:Fin d=>copyAnn i*copyCre j),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · intro j _ hj
    rw [(copyAnn_cre_comm i j hj.symm).eq,sub_self]
  · simp

theorem primitive_commutator_local (i:Fin d) (x:CopyFock (Fin d)) (S T:Finset (Fin d)) :
    (copyAnn i*copyCre i-copyCre i*copyAnn i) x (S,T)=
      (1-(if i∈S then (1:ℂ) else 0)-(if i∈T then (1:ℂ) else 0))*x (S,T) := by
  simp only [LinearMap.sub_apply,PiLp.sub_apply,copyPair_vacancy,copyPair_occupation]
  by_cases hS:i∈S <;> by_cases hT:i∈T <;> simp [hS,hT] <;> ring

theorem primitive_commutator_apply (x:CopyFock (Fin d)) (S T:Finset (Fin d)) :
    (primitiveC d*primitiveU d-primitiveU d*primitiveC d) x (S,T)=
      ((d:ℂ)-(S.card:ℂ)-(T.card:ℂ))*x (S,T) := by
  rw [primitive_commutator_diag,LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  simp only [primitive_commutator_local,← Finset.sum_mul,Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have he:∀ R:Finset (Fin d),(∑ i:Fin d,if i∈R then (1:ℂ) else 0)=(R.card:ℂ):=by
    intro R
    rw [← Finset.sum_filter]
    simp
  rw [he,he]

/-- Grade j matrix, supported at j particles in each coordinate. -/
def MatrixLevel (j:ℕ) (x:CopyFock (Fin d)) : Prop :=
  ∀ S T, ¬(S.card=j ∧ T.card=j)→x (S,T)=0

theorem primitive_commutator_level (x:CopyFock (Fin d)) (j:ℕ) (hx:MatrixLevel j x) :
    (primitiveC d*primitiveU d-primitiveU d*primitiveC d) x=
      ((d:ℂ)-2*(j:ℂ)) • x := by
  ext P
  obtain ⟨S,T⟩:=P
  rw [primitive_commutator_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases h:S.card=j ∧ T.card=j
  · rw [h.1,h.2]; ring
  · rw [hx S T h,mul_zero,mul_zero]

theorem primitiveU_level (x:CopyFock (Fin d)) (j:ℕ) (hx:MatrixLevel j x) :
    MatrixLevel (j+1) (primitiveU d x) := by
  intro S T h
  rw [primitiveU_sum,LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [copyCre_apply]
  split_ifs with hi
  · have h':¬((S.erase i).card=j ∧ (T.erase i).card=j):=by
      intro hh
      apply h
      have hs:=Finset.card_erase_add_one hi.1
      have ht:=Finset.card_erase_add_one hi.2
      exact ⟨by omega,by omega⟩
    rw [hx _ _ h',mul_zero]
  · rfl

theorem primitiveC_level (x:CopyFock (Fin d)) (j:ℕ) (hx:MatrixLevel (j+1) x) :
    MatrixLevel j (primitiveC d x) := by
  intro S T h
  rw [primitiveC_sum,LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [copyAnn_apply]
  split_ifs with hi
  · have h':¬((insert i S).card=j+1 ∧ (insert i T).card=j+1):=by
      intro hh
      apply h
      rw [Finset.card_insert_of_notMem hi.1,Finset.card_insert_of_notMem hi.2] at hh
      exact ⟨by omega,by omega⟩
    rw [hx _ _ h',mul_zero]
  · rfl

theorem primitiveU_pow_level (x:CopyFock (Fin d)) (i k:ℕ) (hx:MatrixLevel i x) :
    MatrixLevel (i+k) ((primitiveU d^k) x) := by
  induction k with
  | zero => simpa only [pow_zero,one_apply_eq_self,add_zero] using hx
  | succ k ih => rw [pow_succ',mul_apply_eq_comp]; exact primitiveU_level _ _ ih

end
end YangEvenCuts
