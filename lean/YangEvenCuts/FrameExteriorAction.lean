import YangEvenCuts.FrameCAR
import YangEvenCuts.PhysicalCreationWedge
import YangEvenCuts.TwoFormCreation

namespace YangEvenCuts
open scoped BigOperators

theorem gradeEmbed_detBasis_one {d:ℕ} (i:Fin d) :
    gradeEmbed (detBasis (singletonIndex i))=fockDelta {i} := by
  ext S
  rw [gradeEmbed_at,fockDelta_apply]
  split_ifs with h h'
  · simp [detBasis,Subtype.ext_iff,singletonIndex,h']
  · simp [detBasis,Subtype.ext_iff,singletonIndex,h']
  · subst S
    simp at h
  · rfl

theorem frame_orbital_expansion {d:ℕ} (e:Frame d) (a:Fin d) :
    e.vec a = ∑ i:Fin d,e.vec a (singletonIndex i) • detBasis (singletonIndex i) := by
  classical
  ext I
  obtain ⟨i,rfl⟩:=singletonIndex_surjective d I
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp [detBasis]
  · intro j _ h
    simp [detBasis,show singletonIndex i≠singletonIndex j from
      fun he=>h ((singletonIndex_injective d he).symm)]
  · simp

theorem frameCre_wedge {n:ℕ} (e:Frame (2*n)) (a:Fin (2*n)) (x:PlaneFock n) :
    star (frameAnn e a) x=wedgeFock (gradeEmbed (e.vec a)) x := by
  classical
  have he:=congrArg gradeEmbed (frame_orbital_expansion e a)
  rw [frameAnn_star,LinearMap.sum_apply,he,gradeEmbed_sum,wedgeFock_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,gradeEmbed_smul,wedgeFock_smul_left,gradeEmbed_detBasis_one]
  rw [Reused.star_ann]
  change e.vec a (singletonIndex i) • Reused.cre i x = _
  rw [cre_eq_wedgeFock]

end YangEvenCuts
