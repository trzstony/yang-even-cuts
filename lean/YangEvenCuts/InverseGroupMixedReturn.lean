import YangEvenCuts.InverseGroupParity
namespace YangEvenCuts
open scoped InnerProductSpace
open Set
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverseReachable_parity_exists (f x:PlaneFock n) (p:ℕ) (hf:InverseFixedParity p f) (hx:InverseOrbitReachable f x):
    ∃ q:ℕ,InverseFixedParity q x:=by
  induction hx with
  | start=>exact ⟨p,hf⟩
  | step A y hA hy ih=>
    obtain ⟨q,hq⟩:=ih
    rcases inverseOrbitGenerator_parity A hA y q hq with H|H
    · exact ⟨q,H⟩
    · exact ⟨q+1,H⟩

theorem inverseGenerator_mixed_return (A:EndOp (PlaneFock n)) (hA:InverseOrbitGenerator n A)
    (x y:PlaneFock n) (p:ℕ) (hx:InverseFixedParity p x) (θ:ℝ) (hθ:0<θ) (hπ:θ≤Real.pi/2):
    ⟪blockTensor (A x) (A y),majoranaRotation (2*n) θ (blockTensor (A x) (A y))⟫_ℂ=
    ⟪blockTensor x y,majoranaRotation (2*n) θ (blockTensor x y)⟫_ℂ:=by
  cases hA with
  | mode e=>exact inverseMode_mixed_return e θ hθ hπ x y
  | toggle i=>
    have H:=inverseToggle_mixed_return (Fin.castAdd (2*n) i) x y p hx θ
    rw [majorana_left] at H
    exact H
  | plane i j hij ζ hζ t=>exact inversePlane_mixed_return i j hij ζ hζ t θ x y

theorem inverseOperatorMonoid_mixed (A:InverseCLM n) (hA:A∈inverseOperatorMonoid n) (θ:ℝ) (hθ:0<θ) (hπ:θ≤Real.pi/2):
    ∀ (x y:PlaneFock n) (p:ℕ),InverseFixedParity p x→
      ⟪blockTensor (A x) (A y),majoranaRotation (2*n) θ (blockTensor (A x) (A y))⟫_ℂ=
      ⟪blockTensor x y,majoranaRotation (2*n) θ (blockTensor x y)⟫_ℂ:=by
  induction hA using Submonoid.closure_induction with
  | mem B hB=>
    obtain ⟨C,hC,rfl⟩:=hB
    intro x y p hx
    exact inverseGenerator_mixed_return C hC x y p hx θ hθ hπ
  | one=>intro x y p hp; rfl
  | mul B C hB hC ihB ihC=>
    intro x y p hx
    obtain ⟨q,hq⟩:=inverseReachable_parity_exists x (C x) p hx (inverseOperatorMonoid_reachable C hC x)
    exact (ihB (C x) (C y) q hq).trans (ihC x y p hx)

theorem inverseOperatorGroup_mixed (A:InverseCLM n) (hA:A∈inverseOperatorGroup n)
    (x y:PlaneFock n) (p:ℕ) (hx:InverseFixedParity p x) (θ:ℝ) (hθ:0<θ) (hπ:θ≤Real.pi/2):
    ⟪blockTensor (A x) (A y),majoranaRotation (2*n) θ (blockTensor (A x) (A y))⟫_ℂ=
      ⟪blockTensor x y,majoranaRotation (2*n) θ (blockTensor x y)⟫_ℂ:=by
  let F:InverseCLM n→Reused.Fk (Fin ((2*n)+(2*n))):=fun B=>blockTensor (B x) (B y)
  have hF:Continuous F:=by
    unfold F blockTensor
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro S
    exact ((PiLp.continuous_apply 2 _ (blockLeft S)).comp (ContinuousLinearMap.apply ℂ _ x).continuous).mul
      ((PiLp.continuous_apply 2 _ (blockRight S)).comp (ContinuousLinearMap.apply ℂ _ y).continuous)
  let G:InverseCLM n→ℂ:=fun B=>⟪F B,majoranaRotation (2*n) θ (F B)⟫_ℂ
  have hG:Continuous G:=hF.inner ((majoranaRotation (2*n) θ).continuous_of_finiteDimensional.comp hF)
  let S:Set (InverseCLM n):={B|G B=⟪blockTensor x y,majoranaRotation (2*n) θ (blockTensor x y)⟫_ℂ}
  have hclosed:IsClosed S:=isClosed_eq hG continuous_const
  have hsub:(inverseOperatorMonoid n:Set (InverseCLM n))⊆S:=fun B hB=>inverseOperatorMonoid_mixed B hB θ hθ hπ x y p hx
  change A∈S
  apply closure_minimal hsub hclosed
  change A∈((inverseOperatorMonoid n).topologicalClosure:Set (InverseCLM n)) at hA
  rwa [Submonoid.coe_topologicalClosure] at hA

end YangEvenCuts
