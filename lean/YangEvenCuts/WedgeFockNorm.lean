import YangEvenCuts.WedgeMaskEquiv
import YangEvenCuts.GradedWedgeAlgebra

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

noncomputable def wedgeFock {d:ℕ} (x y:Reused.Fk (Fin d)) : Reused.Fk (Fin d) :=
  WithLp.toLp 2 (coefficientWedge (WithLp.ofLp x) (WithLp.ofLp y))

theorem wedgeFock_grade {d k l:ℕ} (x:Form d k) (y:Form d l) :
    wedgeFock (gradeEmbed x) (gradeEmbed y)=gradeEmbed (wedge x y) := by
  ext S
  exact coefficientWedge_grade x y S

theorem wedgeKernel_real {d:ℕ} (S T U:Finset (Fin d)) :
    star (wedgeKernel S T U)=wedgeKernel S T U := by
  unfold wedgeKernel shuffleSign
  split_ifs <;> simp [star_pow]

theorem coefficientWedge_real {d:ℕ} (x y:Finset (Fin d)→ℂ)
    (hx:∀ S,star (x S)=x S) (hy:∀ S,star (y S)=y S) (U:Finset (Fin d)) :
    star (coefficientWedge x y U)=coefficientWedge x y U := by
  unfold coefficientWedge
  simp only [star_sum,star_mul,wedgeKernel_real,hx,hy]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  ring

noncomputable def wedgePairTerm {d:ℕ} (x y:Reused.Fk (Fin d)) (q:FourSets (Fin d)) : ℂ :=
  shuffleSign q.1 q.2.1*shuffleSign q.2.2.1 q.2.2.2*
    x q.1*x q.2.2.1*y q.2.2.2*y q.2.1

theorem wedgeKernel_pair_sum {d:ℕ} (S T A B:Finset (Fin d)) :
    (∑ U:Finset (Fin d),wedgeKernel S T U*wedgeKernel A B U)=
      if wedgePairOK (S,T,A,B) then shuffleSign S T*shuffleSign A B else 0 := by
  rw [Finset.sum_eq_single (S∪T)]
  · unfold wedgeKernel wedgePairOK
    by_cases hST:Disjoint S T <;> by_cases hAB:Disjoint A B <;> by_cases he:S∪T=A∪B <;>
      simp [hST,hAB,he,eq_comm]
  · intro U hU hne
    unfold wedgeKernel
    rw [if_neg (fun hh=>hne hh.2.symm),zero_mul]
  · simp

theorem wedgeFock_norm_four {d:ℕ} (x y:Reused.Fk (Fin d))
    (hx:∀ S,star (x S)=x S) (hy:∀ S,star (y S)=y S) :
    ((‖wedgeFock x y‖^2:ℝ):ℂ)=
      ∑ q:FourSets (Fin d),if wedgePairOK q then wedgePairTerm x y q else 0 := by
  rw [EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
  let F := fun (U:Finset (Fin d)) (P Q:Finset (Fin d)×Finset (Fin d)) =>
    wedgeKernel P.1 P.2 U*wedgeKernel Q.1 Q.2 U*
      x P.1*x Q.1*y Q.2*y P.2
  have he : ((‖wedgeFock x y‖^2:ℝ):ℂ)=
      ∑ U:Finset (Fin d),∑ P:Finset (Fin d)×Finset (Fin d),∑ Q:Finset (Fin d)×Finset (Fin d),F U P Q := by
    rw [EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro U hU
    change ((‖coefficientWedge (WithLp.ofLp x) (WithLp.ofLp y) U‖^2:ℝ):ℂ)=_
    rw [Complex.ofReal_pow,← Complex.mul_conj',← Complex.star_def,coefficientWedge_real _ _ hx hy]
    unfold coefficientWedge
    simp only [Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro S hS
    apply Finset.sum_congr rfl
    intro T hT
    apply Finset.sum_congr rfl
    intro A hA
    apply Finset.sum_congr rfl
    intro B hB
    unfold F
    ring
  calc
    _ = ∑ U:Finset (Fin d),∑ P:Finset (Fin d)×Finset (Fin d),∑ Q:Finset (Fin d)×Finset (Fin d),F U P Q := by
      rw [← he,EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
    _ = ∑ P:Finset (Fin d)×Finset (Fin d),∑ Q:Finset (Fin d)×Finset (Fin d),∑ U:Finset (Fin d),F U P Q := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro P hP
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro S hS
      apply Finset.sum_congr rfl
      intro T hT
      apply Finset.sum_congr rfl
      intro A hA
      apply Finset.sum_congr rfl
      intro B hB
      unfold F wedgePairTerm
      rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,wedgeKernel_pair_sum]
      split_ifs <;> ring

theorem wedge_mask_sum_eq_four {d:ℕ} (x y:Reused.Fk (Fin d)) (p q:ℕ)
    (hx:∀ S,S.card≠p→x S=0) (hy:∀ S,S.card≠q→y S=0) (hq:Even q) :
    (∑ r:ThreeSets (Fin d),if wedgeMaskOK r then overlapDisjointTerm x y r.1 r.2.1 r.2.2 else 0)=
      ∑ r:FourSets (Fin d),if wedgePairOK r then wedgePairTerm x y r else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  exact Fintype.sum_equiv (wedgeMaskEquiv (ι:=Fin d))
    (fun r=>overlapDisjointTerm x y r.val.1 r.val.2.1 r.val.2.2)
    (fun r=>wedgePairTerm x y r.val)
    (fun r=>overlapDisjointTerm_wedge x y p q hx hy hq r.val.1 r.val.2.1 r.val.2.2 r.property.2 r.property.1)

theorem wedgeOverlap_norm_eq {d:ℕ} (t:Fin d→ℝ) (ht:∀ i,0<t i)
    (x y:Reused.Fk (Fin d)) (p q:ℕ)
    (hxr:∀ S,star (x S)=x S) (hyr:∀ S,star (y S)=y S)
    (hx:∀ S,S.card≠p→x S=0) (hy:∀ S,S.card≠q→y S=0) (hq:Even q) :
    ⟪overlapLeft t x,overlapRight t y⟫_ℂ=((‖wedgeFock x y‖^2:ℝ):ℂ) := by
  rw [overlap_inner_disjoint t ht x y hxr,wedgeFock_norm_four x y hxr hyr,← wedge_mask_sum_eq_four x y p q hx hy hq]
  simp [Fintype.sum_prod_type,wedgeMaskOK]

end YangEvenCuts
