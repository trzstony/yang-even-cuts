import YangEvenCuts.SpectralCommute
import YangEvenCuts.PhysicalOrderTransfer

/-! The actual Gram square root and its exponential preserve every
exterior grade. This identifies weighted full-Fock norms with operators
on the real determinant spaces. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
noncomputable def gradeProject (d k:ℕ) : Reused.Fk (Fin d) →ₗ[ℂ] Reused.Fk (Fin d) where
  toFun x := gradeEmbed (fun S:DetIndex d k => x S.val)
  map_add' x y := by ext S; simp only [gradeEmbed_at,PiLp.add_apply]; split_ifs <;> simp
  map_smul' a x := by ext S; simp only [gradeEmbed_at,PiLp.smul_apply]; split_ifs <;> simp

theorem gradeProject_apply {d k:ℕ} (x:Reused.Fk (Fin d)) (S:Finset (Fin d)) :
    gradeProject d k x S=if S.card=k then x S else 0 := by
  change gradeEmbed (fun I:DetIndex d k => x I.val) S=_
  rw [gradeEmbed_at]
  split_ifs <;> rfl

theorem gradeProject_fix {d k:ℕ} (v:Form d k) : gradeProject d k (gradeEmbed v)=gradeEmbed v := by
  ext S
  rw [gradeProject_apply,gradeEmbed_at]
  split_ifs <;> rfl

theorem gradeProject_symm {d k:ℕ} (x y:Reused.Fk (Fin d)) :
    Inner.inner ℂ (gradeProject d k x) y=Inner.inner ℂ x (gradeProject d k y) := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl; intro S _
  simp only [RCLike.inner_apply,gradeProject_apply]
  split_ifs <;> simp

theorem gram_grade_invariant {n k:ℕ} (w:Form (2*n) 2) (x:Form (2*n) k) :
    ∃ v:Form (2*n) k, (alN (twoFormLower w)+1) (gradeEmbed x)=gradeEmbed v := by
  by_cases hk:2≤k
  · obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hk
    subst k
    let x' := regrade (Nat.add_comm 2 q) x
    have he : gradeEmbed x'=gradeEmbed x := gradeEmbed_regrade _ _
    have h₁ : twoFormLower w (gradeEmbed x)=gradeEmbed (contractGrade w x') := by
      rw [← he,contractGrade_embed]
    have h₂ : (alN (twoFormLower w)) (gradeEmbed x)=gradeEmbed (wedge w (contractGrade w x')) := by
      rw [alN,mul_apply_eq_comp,h₁,twoForm_creation_grade]
    exact ⟨wedge w (contractGrade w x')+x,by rw [LinearMap.add_apply,one_apply_eq_self,h₂,gradeEmbed_add]⟩
  · have hz : twoFormLower w (gradeEmbed x)=0 := by
      ext S
      rw [PiLp.zero_apply,twoFormLower_grade_support w x S (by omega)]
    refine ⟨x,?_⟩
    rw [LinearMap.add_apply,one_apply_eq_self,alN,mul_apply_eq_comp,hz,map_zero,zero_add]

theorem gradeProject_comm_gram {n k:ℕ} (w:Form (2*n) 2) :
    gradeProject (2*n) k*(alN (twoFormLower w)+1)=
      (alN (twoFormLower w)+1)*gradeProject (2*n) k := by
  let P := gradeProject (2*n) k
  let N := alN (twoFormLower w)+1
  have hN (x y:PlaneFock n) : Inner.inner ℂ (N x) y=Inner.inner ℂ x (N y) := by
    change Inner.inner ℂ ((alN (twoFormLower w)+1) x) y=Inner.inner ℂ x ((alN (twoFormLower w)+1) y)
    simp only [LinearMap.add_apply,one_apply_eq_self,inner_add_left,inner_add_right]
    have hh : (alN (twoFormLower w)).IsSymmetric := by
      unfold alN
      rw [LinearMap.star_eq_adjoint]
      exact LinearMap.isSymmetric_adjoint_mul_self _
    rw [hh x y]
  have hpN (x:PlaneFock n) : P (N (P x))=N (P x) := by
    change gradeProject (2*n) k ((alN (twoFormLower w)+1) (gradeEmbed (fun S:DetIndex (2*n) k => x S.val)))=
      (alN (twoFormLower w)+1) (gradeEmbed (fun S:DetIndex (2*n) k => x S.val))
    obtain ⟨v,hv⟩ := gram_grade_invariant w (fun S:DetIndex (2*n) k => x S.val)
    rw [hv]
    exact gradeProject_fix v
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change Inner.inner ℂ (P (N x)) y=Inner.inner ℂ (N (P x)) y
  calc
    _ = Inner.inner ℂ (N x) (P y) := gradeProject_symm _ _
    _ = Inner.inner ℂ x (N (P y)) := hN _ _
    _ = Inner.inner ℂ x (P (N (P y))) := congrArg (Inner.inner ℂ x) (hpN y).symm
    _ = Inner.inner ℂ (P x) (N (P y)) := (gradeProject_symm _ _).symm
    _ = Inner.inner ℂ (N (P x)) (P y) := (hN _ _).symm
    _ = Inner.inner ℂ (P (N (P x))) y := (gradeProject_symm _ _).symm
    _ = _ := by rw [hpN]

theorem grade_spectral_invariant {n k:ℕ} (w:Form (2*n) 2) (f:ℝ→ℝ) (x:Form (2*n) k) :
    gradeProject (2*n) k (spectralDiag (twoFormLower w) f (gradeEmbed x))=
      spectralDiag (twoFormLower w) f (gradeEmbed x) := by
  have h := congrArg (fun M:FockOp n => M (gradeEmbed x))
    (spectralDiag_commutes_operator (twoFormLower w) (gradeProject (2*n) k) f (gradeProject_comm_gram w))
  change gradeProject (2*n) k (spectralDiag (twoFormLower w) f (gradeEmbed x))=
      spectralDiag (twoFormLower w) f (gradeProject (2*n) k (gradeEmbed x)) at h
  rw [gradeProject_fix] at h
  exact h

end YangEvenCuts
