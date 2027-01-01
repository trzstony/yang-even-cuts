import YangEvenCuts.InverseWedgeMask
import YangEvenCuts.WedgeFockNorm
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000

noncomputable def inverseWedgePairTerm {d:ℕ} (x y:Reused.Fk (Fin d)) (q:FourSets (Fin d)):ℂ:=
  shuffleSign q.1 q.2.1*shuffleSign q.2.2.1 q.2.2.2*
    x q.1*star (x q.2.2.1)*star (y q.2.2.2)*y q.2.1

theorem inverse_wedgeFock_norm_four {d:ℕ} (x y:Reused.Fk (Fin d))
    :
    ((‖wedgeFock x y‖^2:ℝ):ℂ)=
      ∑ q:FourSets (Fin d),if wedgePairOK q then inverseWedgePairTerm x y q else 0 := by
  rw [EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
  let F := fun (U:Finset (Fin d)) (P Q:Finset (Fin d)×Finset (Fin d)) =>
    wedgeKernel P.1 P.2 U*wedgeKernel Q.1 Q.2 U*
      x P.1*star (x Q.1)*star (y Q.2)*y P.2
  have he : ((‖wedgeFock x y‖^2:ℝ):ℂ)=
      ∑ U:Finset (Fin d),∑ P:Finset (Fin d)×Finset (Fin d),∑ Q:Finset (Fin d)×Finset (Fin d),F U P Q := by
    rw [EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro U hU
    change ((‖coefficientWedge (WithLp.ofLp x) (WithLp.ofLp y) U‖^2:ℝ):ℂ)=_
    rw [Complex.ofReal_pow,← Complex.conj_mul',← Complex.star_def]
    unfold coefficientWedge
    simp only [star_sum,star_mul,wedgeKernel_real,Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type]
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
      unfold F inverseWedgePairTerm
      rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,wedgeKernel_pair_sum]
      split_ifs <;> ring


theorem inverse_wedge_mask_sum_eq_four {d:ℕ} (x y:Reused.Fk (Fin d))
    (hx:InverseFixedParity 0 x) (hy:InverseFixedParity 0 y):
    (∑ r:ThreeSets (Fin d),if wedgeMaskOK r then inverseOverlapDisjointTerm x y r.1 r.2.1 r.2.2 else 0)=
      ∑ r:FourSets (Fin d),if wedgePairOK r then inverseWedgePairTerm x y r else 0:=by
  rw [←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter,←Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  exact Fintype.sum_equiv (wedgeMaskEquiv (ι:=Fin d))
    (fun r=>inverseOverlapDisjointTerm x y r.val.1 r.val.2.1 r.val.2.2)
    (fun r=>inverseWedgePairTerm x y r.val)
    (fun r=>inverse_overlapDisjointTerm_wedge x y hx hy r.val.1 r.val.2.1 r.val.2.2 r.property.2 r.property.1)

theorem inverse_wedge_overlap_norm_eq {d:ℕ} (t:Fin d→ℝ) (ht:∀ i,0<t i) (x y:Reused.Fk (Fin d))
    (hx:InverseFixedParity 0 x) (hy:InverseFixedParity 0 y):
    ⟪inverseOverlapLeft t x,inverseOverlapRight t y⟫_ℂ=((‖wedgeFock x y‖^2:ℝ):ℂ):=by
  rw [inverse_overlap_inner_disjoint t ht x y,inverse_wedgeFock_norm_four x y,←inverse_wedge_mask_sum_eq_four x y hx hy]
  simp [Fintype.sum_prod_type,wedgeMaskOK]
end YangEvenCuts
