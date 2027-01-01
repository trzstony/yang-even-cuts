import YangEvenCuts.TransportPhysicalExpectation
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

theorem transportPhase_zero {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A:EndOp E) (R:ℝ) (x:E):transportPhase A R 0 x=x:=by
  unfold transportPhase
  apply (gramBasis A).repr.injective
  ext i
  rw [transportSymbol_repr]
  simp

theorem transportSymbol_one {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A:EndOp E) (x:E):transportSymbol A (fun _=>1) x=x:=by
  apply (gramBasis A).repr.injective
  ext i
  rw [transportSymbol_repr,one_mul]

theorem transportShift_zero {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A:EndOp E):transportShift A 0=1:=by simp [transportShift]

attribute [local irreducible] transportP transportShift twoFormLower fullVolume transportSymbol in
set_option maxHeartbeats 1000000 in
theorem transport_grid_origin {n r s t:ℕ} (w:Form (2*n) 2) (x y z:PlaneFock n)
    (m₁ m₂:ℤ) (hm₁:0≤m₁) (hm₂:0≤m₂):
    transportGrid (b:=r) (c:=s) (e:=t) w x y z m₁ m₂ 0 0 (fun _=>1)=
      fullVolume x y z/(Real.sqrt (yang r s t):ℂ):=by
  unfold transportGrid
  dsimp only
  rw [transportIntClamp_eq m₁ 0 (by omega) hm₁,transportIntClamp_eq m₂ 0 (by omega) hm₂]
  simp only [Int.add_zero,neg_zero,sub_zero,Int.toNat_natCast,transportVolumeLinear_apply]
  have he:transportCharacter (0,0)=(fun _=>1):=by funext p; simp [transportCharacter]
  rw [←he,transport_volume_expansion]
  simp only [zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_zero,sub_zero,transportSymbol_one,transportShift_zero,one_apply_eq_self]
end YangEvenCuts
