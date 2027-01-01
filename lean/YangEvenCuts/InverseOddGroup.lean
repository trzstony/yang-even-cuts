import YangEvenCuts.InverseOddMode
import YangEvenCuts.InverseOddPlane
import YangEvenCuts.InverseOrbitGroupImage
namespace YangEvenCuts
open Set
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def inverseOddCLM (n:ℕ):Submodule ℂ (InverseCLM n):=
  (inverseOddSpan (2*n)).map LinearMap.toContinuousLinearMap.toLinearMap

theorem inverseOddCLM_iff (A:InverseCLM n):A∈inverseOddCLM n↔A.toLinearMap∈inverseOddSpan (2*n):=by
  constructor
  · rintro ⟨B,hB,hBA⟩
    have he: B=A.toLinearMap:=by
      apply LinearMap.ext
      intro x
      exact congrArg (fun C:InverseCLM n=>C x) hBA
    rwa [←he]
  · intro hA
    exact ⟨A.toLinearMap,hA,rfl⟩

theorem inverseGenerator_odd_conj (A:EndOp (PlaneFock n)) (hA:InverseOrbitGenerator n A)
    (X:MajoranaOp (2*n)) (hX:X∈inverseOddSpan (2*n)):
    A*X*star A∈inverseOddSpan (2*n):=by
  cases hA with
  | mode e=>exact inverseOdd_mode_conj e X hX
  | toggle i=>exact inverseOdd_toggle_conj i X hX
  | plane i j hij ζ hζ t=>exact inverseOdd_plane_conj i j hij ζ hζ t X hX

theorem inverseCLM_star_toLinearMap (A:InverseCLM n): (star A).toLinearMap=star A.toLinearMap:=by
  rw [ContinuousLinearMap.star_eq_adjoint,LinearMap.star_eq_adjoint]
  have H:=LinearMap.adjoint_toContinuousLinearMap A.toLinearMap
  exact (congrArg ContinuousLinearMap.toLinearMap H).symm

theorem inverseOddMonoid_conj (A:InverseCLM n) (hA:A∈inverseOperatorMonoid n):
    ∀ X∈inverseOddCLM n,A*X*star A∈inverseOddCLM n:=by
  induction hA using Submonoid.closure_induction with
  | mem B hB=>
    obtain ⟨C,hC,rfl⟩:=hB
    intro X hX
    rw [inverseOddCLM_iff] at hX ⊢
    change (C*X.toLinearMap*(star (LinearMap.toContinuousLinearMap C)).toLinearMap)∈inverseOddSpan (2*n)
    rw [inverseCLM_star_toLinearMap]
    exact inverseGenerator_odd_conj C hC X.toLinearMap hX
  | one=>intro X hX; simpa using hX
  | mul B C hB hC ihB ihC=>
    intro X hX
    rw [star_mul,show B*C*X*(star C*star B)=B*(C*X*star C)*star B by noncomm_ring]
    exact ihB _ (ihC X hX)

theorem inverseOddGroup_conj (A:InverseCLM n) (hA:A∈inverseOperatorGroup n)
    (X:InverseCLM n) (hX:X∈inverseOddCLM n):A*X*star A∈inverseOddCLM n:=by
  let S:Set (InverseCLM n):={B|B*X*star B∈inverseOddCLM n}
  have hcont:Continuous (fun B:InverseCLM n=>B*X*star B):=
    (continuous_id.mul continuous_const).mul ContinuousLinearMap.adjoint.continuous
  have hclosed:IsClosed S:=(Submodule.isClosed_of_finiteDimensional (inverseOddCLM n)).preimage hcont
  have hsub:(inverseOperatorMonoid n:Set (InverseCLM n))⊆S:=fun B hB=>inverseOddMonoid_conj B hB X hX
  change A∈S
  apply closure_minimal hsub hclosed
  change A∈((inverseOperatorMonoid n).topologicalClosure:Set (InverseCLM n)) at hA
  rwa [Submonoid.coe_topologicalClosure] at hA

end YangEvenCuts
