import YangEvenCuts.TransportGridBounds
import YangEvenCuts.TransportInterpLinear
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
abbrev TransportGridIndex (n:ℕ):=Fin (Module.finrank ℂ (PlaneFock n)) × Fin (Module.finrank ℂ (PlaneFock n)) × Fin (Module.finrank ℂ (PlaneFock n))
section
variable {n b c e:ℕ}
noncomputable def transportGridCoeff (w:Form (2*n) 2) (x y z:PlaneFock n) (m₁ m₂:ℤ)
    (p:TransportGridIndex n) (l j:ℤ):ℂ:=
  let R:=particleR n b
  let S:=particleR n c
  let T:=particleR n e
  let A:=twoFormLower w
  let k:=transportIntClamp m₁ l
  let q:=transportIntClamp m₂ j
  let h:=-k-q
  let r:=((b:ℤ)+k).toNat
  let s:=((c:ℤ)+q).toNat
  let t:=((e:ℤ)+h).toNat
  transportVolumeCoeff A A A (transportShift (transportP w R) k) (transportShift (transportP w S) q)
    (transportShift (transportP w T) h) x y z (Real.sqrt (yang r s t)) p
noncomputable def transportGridArg (w:Form (2*n) 2) (b c e:ℕ) (p:TransportGridIndex n):ℝ×ℝ:=
  transportVolumeArg (twoFormLower w) (twoFormLower w) (twoFormLower w)
    (particleR n b) (particleR n c) (particleR n e) p
attribute [local irreducible] transportVolumeCoeff transportVolumeArg transportVolumeLinear transportVolumeSymbol transportShift transportP twoFormLower
set_option maxRecDepth 4096
set_option maxHeartbeats 400000 in
theorem transportGrid_functional (w:Form (2*n) 2) (x y z:PlaneFock n) (m₁ m₂ l j:ℤ) (f:TransportSymbol):
    transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ l j f=
    ∑ p:TransportGridIndex n,transportGridCoeff (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ p l j*f (transportGridArg w b c e p):=by
  unfold transportGrid transportGridCoeff transportGridArg
  dsimp only
  rw [transportVolumeLinear_apply,transportVolumeSymbol_asFunctional]
  rfl

theorem transportIntClamp_idem (m:ℤ) (hm:0≤m) (i:ℤ):
    transportIntClamp m (transportIntClamp m i)=transportIntClamp m i:=by
  obtain ⟨h₁,h₂⟩:=transportIntClamp_bounds m hm i
  exact transportIntClamp_eq m _ h₁ h₂

set_option maxHeartbeats 400000 in
theorem transportGridCoeff_clamp (w:Form (2*n) 2) (x y z:PlaneFock n) (m₁ m₂:ℤ)
    (hm₁:0≤m₁) (hm₂:0≤m₂) (p:TransportGridIndex n) (l j:ℤ):
    transportGridCoeff (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ p l j=
    transportGridCoeff (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ p (transportIntClamp m₁ l) (transportIntClamp m₂ j):=by
  unfold transportGridCoeff
  dsimp only
  rw [transportIntClamp_idem m₁ hm₁ l,transportIntClamp_idem m₂ hm₂ j]

noncomputable def transportGridInterpolant (w:Form (2*n) 2) (x y z:PlaneFock n)
    (b c e:ℕ) (m₁ m₂:ℤ) (f:TransportSymbol) (X:ℝ×ℝ):ℂ:=
  transportInterp2 m₁ m₂ (fun l j=>transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ l j f) X.1 X.2

set_option maxHeartbeats 500000 in
theorem transportGridInterpolant_sum (w:Form (2*n) 2) (x y z:PlaneFock n) (b c e:ℕ)
    (m₁ m₂:ℤ) (f:TransportSymbol) (X:ℝ×ℝ):
    transportGridInterpolant w x y z b c e m₁ m₂ f X=
      ∑ p:TransportGridIndex n,transportInterp2 m₁ m₂
        (transportGridCoeff (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ p) X.1 X.2*f (transportGridArg w b c e p):=by
  unfold transportGridInterpolant
  simp_rw [transportGrid_functional]
  exact transportInterp2_sum_mul m₁ m₂ Finset.univ _ _ _ _

set_option maxHeartbeats 400000 in
theorem transportGridCoeff_bound (w:Form (2*n) 2) (x y z:PlaneFock n) (b c e:ℕ)
    (m₁ m₂:ℤ) (hm₁:0≤m₁) (hm₂:0≤m₂) (p:TransportGridIndex n):
    ∃ A:NNReal,∀ l j,‖transportGridCoeff (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ p l j‖≤(A:ℝ):=by
  exact transport_clamped_grid_bound m₁ m₂ hm₁ hm₂ _ (fun l j=>transportGridCoeff_clamp w x y z m₁ m₂ hm₁ hm₂ p l j)
end
end YangEvenCuts
