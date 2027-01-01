import YangEvenCuts.V3PlaneCoefficient
import YangEvenCuts.V3PairModeRecovery
import YangEvenCuts.V3PrimitiveEventual
import YangEvenCuts.V3PairModeNumeric
import YangEvenCuts.PairModeRecovery
import YangEvenCuts.WickPrimitiveEventual
import YangEvenCuts.PairModePrimitiveUpper
import YangEvenCuts.PairModeNumericEndpoint

namespace YangEvenCuts
open scoped BigOperators
section
variable {r s t:ℕ}
local notation "n" => r+s+t
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)

attribute [local irreducible] primitiveE primitiveGramPower primitiveProjection gradeEmbed normalizedLower leadingPairForm
set_option maxHeartbeats 850000 in
set_option maxRecDepth 4096 in
theorem v3PairMode_leading_eventual :
    ∃ R:ℕ, 1  ≤  R  ∧  ∀ (r s t:ℕ), R  ≤  r  →  r  ≤  s  →  s  ≤  t  → 
      ∀ (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t)),
      ‖x‖=1  →  ‖y‖=1  →  ‖z‖=1  → 
      volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ)  → 
      ∃ i₀:Fin (Module.finrank ℂ (HilbertForm (2*(r+s+t)) 2)), i₀.val=0 ∧
      let w:=leadingPairForm (particleR (r+s+t) s) (gradeEmbed (WithLp.ofLp y)) i₀
      1-2*pairModeErrC*(r:ℝ)^(-(1/1100:ℝ)) ≤
        ‖normalizedLower (particleR (r+s+t) s) w (gradeEmbed (WithLp.ofLp y))‖^2 := by
  obtain ⟨R₁,hR₁,hW⟩:=v3Primitive_bound_eventual
  obtain ⟨R₂,hR₂⟩:=primitive_correlation_eventual
  obtain ⟨R₃,hR₃⟩:=pairMode_index_window
  have hc:0 < pairModeErrC:=by unfold pairModeErrC; positivity
  obtain ⟨R₄,hR₄⟩:=pairMode_pow_cutoff (1/1100) (4*pairModeErrC) (by norm_num) (by positivity)
  refine ⟨R₁+R₂+R₃+R₄+1,by omega,?_⟩
  intro r s t hr hrs hst x y z hx hy hz he
  let p:ℕ:=2*r
  let q:ℕ:=2*s
  let L:ℝ:=(p:ℝ)^(1/1000:ℝ)/20
  have hr0:0 < r:=by omega
  have hp:2 ≤ p:=by dsimp [p]; omega
  have hq:0 < q:=by dsimp [q]; omega
  have hpq:p ≤ q:=by dsimp [p,q]; omega
  have hpp:0 < (p:ℝ):=by positivity
  have hqq:0 < (q:ℝ):=by positivity
  obtain ⟨hL,hL',hL0,hLJ,hLq⟩:=hR₃ p p (by dsimp [p]; omega) le_rfl
  obtain ⟨i,hiq,hil,hiu,hiE⟩:=hR₂ (r:=r) (s:=s) (t:=t) (by omega) hrs hst x y z hx hy hz he L (by simpa only [L,p,Nat.cast_mul,Nat.cast_ofNat] using hL) (by simpa only [L,p,Nat.cast_mul,Nat.cast_ofNat] using hL')
  have hi0:0 < (i:ℝ):=lt_of_lt_of_le (by positivity) hil
  have hi:1 ≤ i:=by exact_mod_cast (show 0 < (i:ℝ) from hi0)
  have hiJ:i ≤ wickJ p:=by exact_mod_cast (hiu.trans hLJ)
  have hiq':2*i ≤ q:=by
    have h:(2:ℝ)*i ≤ q:=by
      change 6*L ≤ (p:ℝ) at hLq
      have hh:(p:ℝ)≤q:=by exact_mod_cast hpq
      linarith only [hiu,hLq,hh]
    exact_mod_cast h
  obtain ⟨i₀,hi₀,hw⟩:=hW r s t (by omega) hrs hst x y z hx hy hz he
  let w:=leadingPairForm (particleR (r+s+t) s) (gradeEmbed (WithLp.ofLp y)) i₀
  let μ:=‖normalizedLower (particleR (r+s+t) s) w (gradeEmbed (WithLp.ofLp y))‖^2
  let τ:=wickTau p μ
  have hμ:0 ≤ μ:=by unfold μ; positivity
  have hτ:0 < τ:=by
    unfold τ wickTau
    have hh:(1/2:ℝ) ≤ max (1/2) (max (Real.sqrt μ) μ):=le_max_left _ _
    linarith only [hh,Real.rpow_nonneg (show 0 ≤ (p:ℝ) by positivity) (-(1/100:ℝ))]
  have hWW:=hw i hi hiJ
  change ‖primitiveProjection (2*(r+s+t)) i (primitiveGramPower (WithLp.ofLp y) i)‖^2 ≤ 
    (2*particleR (r+s+t) s*τ)^i/(i.factorial:ℝ) at hWW
  rw [pairMode_middle_normalization (r:=r) (s:=s) (t:=t) hr0] at hWW
  have hbound:=pairMode_primitive_upper (WithLp.ofLp y) hq (show 2*q ≤ 2*(r+s+t) by dsimp [q]; omega) hiq' τ hτ.le hWW
  have hcorr:Real.exp (-200*Real.log ((p:ℝ)+2)^2) ≤ primitiveE (WithLp.ofLp y) i:=by
    simpa only [p,Nat.cast_mul,Nat.cast_ofNat] using hiE
  have hτbound:Real.exp (-200*Real.log ((p:ℝ)+2)^2)≤τ^i*Real.exp ((i:ℝ)^2/q):=hcorr.trans hbound
  have hlarge:=hR₄ r (by omega)
  refine ⟨i₀,hi₀,?_⟩
  change _≤ μ
  exact v3PairMode_numeric_endpoint hr0 (by dsimp [p]; omega : r≤p) hp hpq hμ hil hiu hlarge hτbound

end

/-- The very same leading direction selected by the primitive estimate has
all plane coefficients at most 4/s in square. -/
theorem v3PairMode_leading_planes_eventual :
    ∃ N:ℕ,1 ≤ N ∧ ∀ r s t:ℕ,N ≤ r → r ≤ s → s ≤ t →
      ∀ (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s))
        (z:HilbertForm (2*(r+s+t)) (2*t)),‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
      volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ) →
      ∃ i₀:Fin (Module.finrank ℂ (HilbertForm (2*(r+s+t)) 2)),i₀.val=0 ∧
      let w:=leadingPairForm (particleR (r+s+t) s) (gradeEmbed (WithLp.ofLp y)) i₀
      let μ:=‖normalizedLower (particleR (r+s+t) s) w (gradeEmbed (WithLp.ofLp y))‖^2
      1-2*pairModeErrC*(r:ℝ)^(-(1/1100:ℝ))≤ μ ∧
      ∃ (e:Frame (2*(r+s+t))) (b:Fin (r+s+t)→ℝ),
        (∀ j,0≤b j) ∧ (∑ j,b j^2)=1 ∧
        (∀ K,w K=∑ j,(b j:ℂ)*wedge (e.vec (evenCoord j)) (e.vec (oddCoord j)) K) ∧
        ∀ j,b j^2 ≤ 4/(s:ℝ) := by
  obtain ⟨R,hR,H⟩:=v3PairMode_leading_eventual
  have hc:0<pairModeErrC:=by unfold pairModeErrC; positivity
  obtain ⟨Q,hQ⟩:=pairMode_pow_cutoff (1/1100) (4*pairModeErrC) (by norm_num) (by positivity)
  refine ⟨R+Q+1,by omega,?_⟩
  intro r s t hr hrs hst x y z hx hy hz he
  obtain ⟨i₀,hi₀,hm⟩:=H r s t (by omega) hrs hst x y z hx hy hz he
  refine ⟨i₀,hi₀,hm,?_⟩
  let S:=particleR (r+s+t) s
  let ξ:=gradeEmbed (WithLp.ofLp y)
  let w:=leadingPairForm S ξ i₀
  let μ:=‖normalizedLower S w ξ‖^2
  have hμ:1/2≤ μ:=by
    have hh:=hQ r (by omega)
    have hp:0<(r:ℝ)^(1/1100:ℝ):=Real.rpow_pos_of_pos (by exact_mod_cast (show 0<r by omega)) _
    have hl:2*pairModeErrC*(r:ℝ)^(-(1/1100:ℝ))≤1/2:=by
      rw [Real.rpow_neg (by positivity),←div_eq_mul_inv]
      apply (div_le_iff₀ hp).mpr
      linarith
    change 1-2*pairModeErrC*(r:ℝ)^(-(1/1100:ℝ))≤ μ at hm
    linarith
  have hS:0<S:=actual_slotR_pos (by omega) hrs hst (1:Fin 3)
  have hξ:‖ξ‖=1:=physicalSlot_norm x y z hx hy hz 1
  have hSlo:(s:ℝ)/2≤S:=by
    have hh:=(particleR_middle_bounds (by omega :0<r) hrs hst).1
    push_cast at hh
    dsimp [S]; linarith only [hh]
  have hprod:(s:ℝ)/4≤S*μ:=by
    have hh:=mul_le_mul hSlo hμ (by norm_num) (by positivity)
    nlinarith only [hh]
  exact v3Leading_frame_coefficients s (by omega) S hS ξ hξ i₀ hprod

end YangEvenCuts
