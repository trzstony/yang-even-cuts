import YangEvenCuts.InversePairStationarity
import YangEvenCuts.FrameExteriorAnn
import YangEvenCuts.InverseDampNumeric
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace YangEvenCuts
open Set
set_option maxHeartbeats 450000
variable {n:ℕ}

inductive InverseOrbitGenerator (n:ℕ) : EndOp (PlaneFock n) → Prop
  | mode (e:Frame (2*n)):InverseOrbitGenerator n (frameExteriorMap e)
  | toggle (i:Fin (2*n)):InverseOrbitGenerator n (majoranaPlus Reused.ann i)
  | plane (i j:Fin (2*n)) (hij:i≠j) (ζ:ℂ) (hζ:‖ζ‖=1) (θ:ℝ):
    InverseOrbitGenerator n (inversePairRotation i j ζ θ)

theorem inverseOrbitGenerator_norm (A:EndOp (PlaneFock n)) (hA:InverseOrbitGenerator n A) (x:PlaneFock n):
    ‖A x‖=‖x‖:=by
  cases hA with
  | mode e=>exact frameExteriorMap_norm e x
  | toggle i=>apply star_mul_one_norm; rw [majoranaPlus_star,majoranaPlus_sq _ Reused.car_ann]
  | plane i j hij ζ hζ θ=>exact star_mul_one_norm _ (inversePairRotation_unitary i j hij ζ hζ θ) x

inductive InverseOrbitReachable {n:ℕ} (f:PlaneFock n):PlaneFock n→Prop
  | start:InverseOrbitReachable f f
  | step (A:EndOp (PlaneFock n)) (x:PlaneFock n) (hA:InverseOrbitGenerator n A)
      (hx:InverseOrbitReachable f x):InverseOrbitReachable f (A x)

noncomputable def inverseOrbit {n:ℕ} (f:PlaneFock n):Set (PlaneFock n):=closure {x|InverseOrbitReachable f x}

theorem inverseOrbit_start (f:PlaneFock n):f∈inverseOrbit f:=subset_closure (InverseOrbitReachable.start)

theorem inverseOrbit_norm (f x:PlaneFock n) (hx:x∈inverseOrbit f):‖x‖=‖f‖:=by
  have hsub:{x|InverseOrbitReachable f x}⊆{x:PlaneFock n|‖x‖=‖f‖}:=by
    intro y hy
    change InverseOrbitReachable f y at hy
    induction hy with
    | start=>rfl
    | step A y hA hy ih=>exact (inverseOrbitGenerator_norm A hA y).trans ih
  exact closure_minimal hsub (isClosed_eq continuous_norm continuous_const) hx

theorem inverseOrbit_compact (f:PlaneFock n):IsCompact (inverseOrbit f):=by
  apply (isCompact_sphere (0:PlaneFock n) ‖f‖).of_isClosed_subset isClosed_closure
  intro y hy
  simpa [Metric.mem_sphere,dist_eq_norm] using inverseOrbit_norm f y hy

theorem inverseOrbit_step (f x:PlaneFock n) (A:EndOp (PlaneFock n))
    (hA:InverseOrbitGenerator n A) (hx:x∈inverseOrbit f):A x∈inverseOrbit f:=by
  have hcont:Continuous A:=A.continuous_of_finiteDimensional
  have h₁:A '' closure {x|InverseOrbitReachable f x}⊆closure (A '' {x|InverseOrbitReachable f x}):=
    image_closure_subset_closure_image hcont
  have h₂:A '' {x|InverseOrbitReachable f x}⊆{x|InverseOrbitReachable f x}:=by
    rintro y ⟨v,hv,rfl⟩
    exact InverseOrbitReachable.step A v hA hv
  exact closure_mono h₂ (h₁ ⟨x,hx,rfl⟩)

noncomputable def inverseP (f:PlaneFock n) (z:ℝ):ℝ:=sSup ((fun x=>‖inverseDamp z x‖^2) '' inverseOrbit f)

theorem inverseP_attained (f:PlaneFock n) (z:ℝ):
    ∃ x∈inverseOrbit f,‖inverseDamp z x‖^2=inverseP f z:=by
  have hcont:Continuous (fun x:PlaneFock n=>‖inverseDamp z x‖^2):=by
    unfold inverseDamp
    exact ((fockD (fun (_:Fin (2*n))=>Real.exp (-z/2))).continuous_of_finiteDimensional.norm).pow 2
  have hne:(inverseOrbit f).Nonempty:=⟨f,inverseOrbit_start f⟩
  obtain ⟨x,hx,hmax⟩:=(inverseOrbit_compact f).exists_isMaxOn hne hcont.continuousOn
  refine ⟨x,hx,?_⟩
  unfold inverseP
  apply le_antisymm
  · apply le_csSup ((inverseOrbit_compact f).image hcont).bddAbove
    exact ⟨x,hx,rfl⟩
  · apply csSup_le (hne.image _)
    rintro _ ⟨y,hy,rfl⟩
    exact hmax hy

theorem inverseP_upper_point (f x:PlaneFock n) (z:ℝ) (hx:x∈inverseOrbit f):
    ‖inverseDamp z x‖^2 ≤ inverseP f z:=by
  unfold inverseP
  apply le_csSup
  · apply IsCompact.bddAbove
    apply (inverseOrbit_compact f).image
    unfold inverseDamp
    exact ((fockD (fun (_:Fin (2*n))=>Real.exp (-z/2))).continuous_of_finiteDimensional.norm).pow 2
  · exact ⟨x,hx,rfl⟩

theorem inverseP_max_stationary (f x:PlaneFock n) (z:ℝ) (hx:x∈inverseOrbit f) (hmax:‖inverseDamp z x‖^2=inverseP f z)
    (A:EndOp (PlaneFock n)) (hA:InverseOrbitGenerator n A):
    ‖inverseDamp z (A x)‖^2≤‖inverseDamp z x‖^2:=by
  rw [hmax]
  exact inverseP_upper_point f _ z (inverseOrbit_step f x A hA hx)

end YangEvenCuts
