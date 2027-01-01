import YangEvenCuts.WickCrossInverse
import YangEvenCuts.PhysicalCreationWedge

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickFock (b:ℝ) : Reused.Fk (WickLabel d) →ₗ[ℂ] WickOp d where
  toFun v := ∑ S:Finset (WickLabel d),v S • wickWord b S.sort
  map_add' v w := by simp [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp [PiLp.smul_apply,smul_smul,Finset.smul_sum]

theorem wickFock_apply (b:ℝ) (v:Reused.Fk (WickLabel d)) :
    wickFock b v=∑ S:Finset (WickLabel d),v S • wickWord b S.sort := rfl

theorem wickFock_delta (b:ℝ) (S:Finset (WickLabel d)) :
    wickFock b (fockDelta S)=wickWord b S.sort := by
  rw [wickFock_apply,Finset.sum_eq_single S]
  · simp [fockDelta_apply]
  · intro T _ h; simp [fockDelta_apply,h]
  · simp

theorem fockDelta_span (v:Reused.Fk (Fin d)) :
    (∑ S:Finset (Fin d),v S • fockDelta S)=v := by
  ext T
  simp [fockDelta_apply,smul_eq_mul,mul_ite,Finset.sum_ite_eq]

theorem fockDelta_cre (a:Fin d) (S:Finset (Fin d)) :
    Reused.cre a (fockDelta S)=if a∈S then 0 else Reused.sg a S • fockDelta (insert a S) := by
  classical
  ext T
  rw [Reused.cre_apply,fockDelta_apply]
  by_cases ha:a∈S
  · rw [if_pos ha]
    by_cases ht:a∈T
    · have hh:T.erase a≠S:=fun e=>Finset.notMem_erase a T (e.symm ▸ ha)
      rw [if_pos ht,if_neg hh]
      simp
    · simp [ht]
  · rw [if_neg ha,PiLp.smul_apply,fockDelta_apply,smul_eq_mul]
    by_cases ht:a∈T
    · rw [if_pos ht]
      by_cases h:T.erase a=S
      · rw [if_pos h,h,if_pos (by rw [← h,Finset.insert_erase ht])]
      · rw [if_neg h,if_neg (fun e=>h (by rw [e,Finset.erase_insert ha]))]
        simp
    · have hh:T≠insert a S:=fun e=>ht (e.symm ▸ Finset.mem_insert_self a S)
      rw [if_neg ht,if_neg hh,mul_zero]

theorem fockDelta_ann (a:Fin d) (S:Finset (Fin d)) :
    Reused.ann a (fockDelta S)=if a∈S then Reused.sg a (S.erase a) • fockDelta (S.erase a) else 0 := by
  classical
  ext T
  rw [Reused.ann_apply,fockDelta_apply]
  by_cases ha:a∈S
  · rw [if_pos ha,PiLp.smul_apply,fockDelta_apply,smul_eq_mul]
    by_cases ht:a∈T
    · have hh:T≠S.erase a:=fun e=>Finset.notMem_erase a S (e ▸ ht)
      rw [if_pos ht,if_neg hh,mul_zero]
    · rw [if_neg ht]
      by_cases h:insert a T=S
      · have hh:T=S.erase a:=by rw [← h,Finset.erase_insert ht]
        rw [if_pos h,if_pos hh,hh]
      · rw [if_neg h,if_neg (fun e=>h (by rw [e,Finset.insert_erase ha])),mul_zero,mul_zero]
  · rw [if_neg ha]
    by_cases ht:a∈T
    · simp [ht]
    · have hh:insert a T≠S:=fun e=>ha (e ▸ Finset.mem_insert_self a T)
      rw [if_neg ht,if_neg hh]
      simp

theorem wickFock_grade (b:ℝ) {a:ℕ} (v:Form (d+d) a) :
    wickFock b (gradeEmbed v)=wickOnForm b v := by
  classical
  rw [wickFock_apply,wickOnForm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S:Finset (WickLabel d)=>S.card=a)]
  have hz : (∑ S ∈ Finset.univ.filter (fun S:Finset (WickLabel d)=>¬S.card=a),
      gradeEmbed v S • wickWord b S.sort) = 0 := by
    apply Finset.sum_eq_zero
    intro S h
    rw [gradeEmbed_support v S (by simpa using h),zero_smul]
  rw [hz,add_zero]
  symm
  apply Finset.sum_bij (fun I _=>I.val)
  · intro I _; simp [I.property]
  · intro I _ J _ h; exact Subtype.ext h
  · intro S h; exact ⟨⟨S,by simpa using h⟩,Finset.mem_univ _,rfl⟩
  · intro I _; rw [gradeEmbed_at,dif_pos I.property]

end
end YangEvenCuts
