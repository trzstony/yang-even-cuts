import YangEvenCuts.InverseOperatorGroup
namespace YangEvenCuts
open scoped InnerProductSpace
open Set
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverseReachable_trans (f x y:PlaneFock n) (hx:InverseOrbitReachable f x) (hy:InverseOrbitReachable x y):
    InverseOrbitReachable f y:=by
  induction hy with
  | start=>exact hx
  | step A y hA hy ih=>exact InverseOrbitReachable.step A y hA ih

theorem inverseOperatorMonoid_reachable (A:InverseCLM n) (hA:A∈inverseOperatorMonoid n):
    ∀ f:PlaneFock n,InverseOrbitReachable f (A f):=by
  induction hA using Submonoid.closure_induction with
  | mem B hB=>
    obtain ⟨C,hC,rfl⟩:=hB
    intro f
    exact InverseOrbitReachable.step C f hC InverseOrbitReachable.start
  | one=>intro f; exact InverseOrbitReachable.start
  | mul B C hB hC ihB ihC=>
    intro f
    exact inverseReachable_trans f (C f) (B (C f)) (ihC f) (ihB (C f))

theorem inverseReachable_monoid (f x:PlaneFock n) (hx:InverseOrbitReachable f x):
    ∃ A:InverseCLM n,A∈inverseOperatorMonoid n ∧ A f=x:=by
  induction hx with
  | start=>exact ⟨1,Submonoid.one_mem _,rfl⟩
  | step A x hA hx ih=>
    obtain ⟨B,hB,hBx⟩:=ih
    refine ⟨LinearMap.toContinuousLinearMap A*B,Submonoid.mul_mem _ (inverseOperatorMonoid_generator A hA) hB,?_⟩
    rw [ContinuousLinearMap.mul_apply,hBx]
    rfl

theorem inverseOperatorMonoid_image (f:PlaneFock n):
    (fun A:InverseCLM n=>A f) '' (inverseOperatorMonoid n:Set (InverseCLM n))={x|InverseOrbitReachable f x}:=by
  ext x
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact inverseOperatorMonoid_reachable A hA f
  · intro hx
    obtain ⟨A,hA,rfl⟩:=inverseReachable_monoid f x hx
    exact ⟨A,hA,rfl⟩

theorem inverseOperatorGroup_image (f:PlaneFock n):
    (fun A:InverseCLM n=>A f) '' (inverseOperatorGroup n:Set (InverseCLM n))=inverseOrbit f:=by
  let E:InverseCLM n→PlaneFock n:=fun A=>A f
  have hE:Continuous E:=(ContinuousLinearMap.apply ℂ (PlaneFock n) f).continuous
  have he:E '' (inverseOperatorMonoid n:Set (InverseCLM n))={x|InverseOrbitReachable f x}:=inverseOperatorMonoid_image f
  change E '' (inverseOperatorGroup n:Set (InverseCLM n))=closure {x|InverseOrbitReachable f x}
  rw [←he]
  apply le_antisymm
  · change E '' closure (inverseOperatorMonoid n:Set (InverseCLM n))⊆closure (E '' (inverseOperatorMonoid n:Set (InverseCLM n)))
    exact image_closure_subset_closure_image hE
  · apply closure_minimal _ ((inverseOperatorGroup_compact n).image hE).isClosed
    exact image_mono (Submonoid.le_topologicalClosure (inverseOperatorMonoid n))

theorem inverseP_operator_attained (f:PlaneFock n) (z:ℝ):
    ∃ A:InverseCLM n,A∈inverseOperatorGroup n ∧ ‖inverseDamp z (A f)‖^2=inverseP f z:=by
  obtain ⟨x,hx,hmax⟩:=inverseP_attained f z
  rw [←inverseOperatorGroup_image f] at hx
  obtain ⟨A,hA,rfl⟩:=hx
  exact ⟨A,hA,hmax⟩

end YangEvenCuts
