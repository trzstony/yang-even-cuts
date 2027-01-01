import YangEvenCuts.TwoFormCreation

/-! The contraction and its adjoint on exact exterior grades. -/
namespace YangEvenCuts
open scoped InnerProductSpace BigOperators

theorem gradeEmbed_inner {d k:ℕ} (x y:Form d k) :
    Inner.inner ℂ (gradeEmbed x) (gradeEmbed y)=inner x y := by
  classical
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,inner]
  let P : Finset (Fin d)→Prop := fun S => S.card=k
  let f : Finset (Fin d)→ℂ := fun S => star (gradeEmbed x S)*gradeEmbed y S
  have h := Fintype.sum_subtype_add_sum_subtype P f
  have hz : ∑ S:{S:Finset (Fin d)//¬P S}, f S.val=0 := by
    apply Finset.sum_eq_zero; intro S _
    simp [f,gradeEmbed_at,P,S.property]
  rw [hz,add_zero] at h
  change (∑ S,gradeEmbed y S*star (gradeEmbed x S))=_
  simp_rw [mul_comm (gradeEmbed y _) (star _)]
  change (∑ S,f S)=_
  rw [← h]
  apply Finset.sum_congr rfl; intro S _
  simp [f,gradeEmbed_at,P,S.property]

theorem pair_ann_grade_support {d k:ℕ} (i j:Fin d) (v:Form d k)
    (S:Finset (Fin d)) (hS:S.card+2≠k) :
    (Reused.ann j (Reused.ann i (gradeEmbed v))) S=0 := by
  rw [Reused.ann_apply]
  by_cases hj:j∈S
  · simp [hj]
  · rw [if_neg hj,Reused.ann_apply]
    by_cases hi:i∈insert j S
    · simp [hi]
    · rw [if_neg hi,gradeEmbed_at]
      have hcard : (insert i (insert j S)).card≠k := by
        rw [Finset.card_insert_of_notMem hi,Finset.card_insert_of_notMem hj]
        omega
      rw [dif_neg hcard,mul_zero,mul_zero]

theorem twoFormLower_grade_support {n k:ℕ} (w:Form (2*n) 2) (v:Form (2*n) k)
    (S:Finset (Fin (2*n))) (hS:S.card+2≠k) :
    twoFormLower w (gradeEmbed v) S=0 := by
  unfold twoFormLower
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,PiLp.smul_apply,smul_eq_mul,
    WithLp.ofLp_sum,Finset.sum_apply,mul_apply_eq_comp]
  have h : (∑ i:Fin (2*n),∑ j:Fin (2*n),star (skewOfForm w i j)*
      (Reused.ann j (Reused.ann i (gradeEmbed v))) S)=0 := by
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    rw [pair_ann_grade_support i j v S hS,mul_zero]
  rw [h,mul_zero]

noncomputable def contractGrade {n k:ℕ} (w:Form (2*n) 2) (v:Form (2*n) (k+2)) : Form (2*n) k :=
  fun S => twoFormLower w (gradeEmbed v) S.val

theorem contractGrade_embed {n k:ℕ} (w:Form (2*n) 2) (v:Form (2*n) (k+2)) :
    gradeEmbed (contractGrade w v)=twoFormLower w (gradeEmbed v) := by
  ext S
  rw [gradeEmbed_at]
  by_cases h:S.card=k
  · rw [dif_pos h]; rfl
  · rw [dif_neg h,twoFormLower_grade_support w v S (by omega)]

theorem contractGrade_adjoint {n k:ℕ} (w:Form (2*n) 2) (v:Form (2*n) (k+2)) (x:Form (2*n) k) :
    inner x (contractGrade w v)=inner (regrade (Nat.add_comm 2 k) (wedge w x)) v := by
  rw [← gradeEmbed_inner,contractGrade_embed,← LinearMap.adjoint_inner_left,← LinearMap.star_eq_adjoint,
    twoForm_creation_grade,← gradeEmbed_regrade (Nat.add_comm 2 k),gradeEmbed_inner]

end YangEvenCuts
