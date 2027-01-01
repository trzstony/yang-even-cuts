import YangEvenCuts.WedgeConvolution

namespace YangEvenCuts
open scoped BigOperators

theorem grade_sum_support {d k:ℕ} (x:Form d k) (f:Finset (Fin d)→ℂ) :
    ∑ I:Finset (Fin d), f I*gradeEmbed x I =
      ∑ I:DetIndex d k, f I.val*x I := by
  classical
  let P : Finset (Fin d)→Prop := fun I => I.card=k
  let g : Finset (Fin d)→ℂ := fun I => f I*gradeEmbed x I
  have h := Fintype.sum_subtype_add_sum_subtype P g
  have hz : ∑ I:{I:Finset (Fin d)//¬P I},g I.val=0 := by
    apply Finset.sum_eq_zero
    intro I _
    simp [g,gradeEmbed_at,P,I.property]
  rw [hz,add_zero] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro I _
  simp [g,P,gradeEmbed_at,I.property]

theorem coefficientWedge_grade {d k l:ℕ} (x:Form d k) (y:Form d l) (S:Finset (Fin d)) :
    coefficientWedge (WithLp.ofLp (gradeEmbed x)) (WithLp.ofLp (gradeEmbed y)) S =
      gradeEmbed (wedge x y) S := by
  classical
  have he : coefficientWedge (WithLp.ofLp (gradeEmbed x)) (WithLp.ofLp (gradeEmbed y)) S=
      ∑ I:DetIndex d k,∑ J:DetIndex d l,wedgeKernel I.val J.val S*x I*y J := by
    unfold coefficientWedge
    calc
      _ = ∑ I:Finset (Fin d), (∑ J:Finset (Fin d),wedgeKernel I J S*gradeEmbed y J)*gradeEmbed x I := by
        apply Finset.sum_congr rfl; intro I _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro J _
        ring
      _ = ∑ I:DetIndex d k, (∑ J:Finset (Fin d),wedgeKernel I.val J S*gradeEmbed y J)*x I := grade_sum_support x _
      _ = _ := by
        apply Finset.sum_congr rfl; intro I _
        rw [grade_sum_support y,Finset.sum_mul]
        apply Finset.sum_congr rfl; intro J _
        ring
  rw [he,gradeEmbed_at]
  by_cases hs:S.card=k+l
  · rw [dif_pos hs]
    unfold wedge wedgeKernel
    apply Finset.sum_congr rfl; intro I _
    apply Finset.sum_congr rfl; intro J _
    split_ifs <;> ring
  · rw [dif_neg hs]
    apply Finset.sum_eq_zero; intro I _
    apply Finset.sum_eq_zero; intro J _
    unfold wedgeKernel
    rw [if_neg]
    · ring
    · intro h
      apply hs
      rw [← h.2,Finset.card_union_of_disjoint h.1,I.property,J.property]

theorem gradeEmbed_regrade {d k l:ℕ} (h:k=l) (v:Form d k) :
    gradeEmbed (regrade h v)=gradeEmbed v := by subst l; rfl

/-- Associativity of the actual determinant-coordinate wedge. -/
theorem wedge_assoc_regrade {d k l m:ℕ} (x:Form d k) (y:Form d l) (z:Form d m) :
    regrade (Nat.add_assoc k l m) (wedge (wedge x y) z)=wedge x (wedge y z) := by
  apply gradeEmbed_injective
  rw [gradeEmbed_regrade]
  ext S
  rw [← coefficientWedge_grade (wedge x y) z S,← coefficientWedge_grade x (wedge y z) S]
  have hxy : WithLp.ofLp (gradeEmbed (wedge x y))=
      coefficientWedge (WithLp.ofLp (gradeEmbed x)) (WithLp.ofLp (gradeEmbed y)) := by
    funext T
    exact (coefficientWedge_grade x y T).symm
  have hyz : WithLp.ofLp (gradeEmbed (wedge y z))=
      coefficientWedge (WithLp.ofLp (gradeEmbed y)) (WithLp.ofLp (gradeEmbed z)) := by
    funext T
    exact (coefficientWedge_grade y z T).symm
  rw [hxy,hyz,coefficientWedge_assoc]

theorem regrade_apply_wedge {d k l:ℕ} (h:k=l) (x:Form d k) (S:DetIndex d l) :
    regrade h x S=x ⟨S.val,S.property.trans h.symm⟩ := by
  subst l
  rfl

theorem wedge_comm_regrade {d k l:ℕ} (x:Form d k) (y:Form d l) :
    regrade (Nat.add_comm l k) (wedge y x)=(-1:ℂ)^(k*l) • wedge x y := by
  funext S
  rw [regrade_apply_wedge]
  unfold wedge
  rw [Finset.sum_comm]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro I _
  apply Finset.sum_congr rfl; intro J _
  by_cases h:Disjoint I.val J.val ∧ I.val∪J.val=S.val
  · have h' : Disjoint J.val I.val ∧ J.val∪I.val=S.val := ⟨h.1.symm,by rw [Finset.union_comm]; exact h.2⟩
    rw [if_pos h',if_pos h,shuffleSign_swap J.val I.val h'.1,I.property,J.property,Nat.mul_comm l k]
    ring
  · have h' : ¬(Disjoint J.val I.val ∧ J.val∪I.val=S.val) := by
      intro hh; exact h ⟨hh.1.symm,by rw [Finset.union_comm]; exact hh.2⟩
    rw [if_neg h',if_neg h,mul_zero]

end YangEvenCuts
