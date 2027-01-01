import YangEvenCuts.WickPrimitiveEventual
import YangEvenCuts.PairModePrimitiveUpper
import YangEvenCuts.PairModeNumericEndpoint

namespace YangEvenCuts
section
variable {r s t:ℕ}
local notation "n" => r+s+t
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)

theorem pairMode_middle_normalization (hr:0 < r) :
    2*particleR n s=((2*s:ℕ):ℝ)*(1-particleFraction d (2*s)) := by
  unfold particleR particleFraction
  push_cast
  have h:(r:ℝ)+s+t≠0:=by positivity
  field_simp

attribute [local irreducible] primitiveE primitiveGramPower primitiveProjection gradeEmbed normalizedLower leadingPairForm
set_option maxHeartbeats 850000 in
set_option maxRecDepth 4096 in
theorem pairMode_middle_eventual (C₀:ℝ) (hC:0 < C₀) :
    ∃ R:ℕ, 1  ≤  R  ∧  ∀ (r s t:ℕ), R  ≤  r  →  r  ≤  s  →  s  ≤  t  →  (s:ℝ) ≤ C₀*(r:ℝ)^2  → 
      ∀ (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t)),
      ‖x‖=1  →  ‖y‖=1  →  ‖z‖=1  → 
      volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ)  → 
      ∃ w:Form (2*(r+s+t)) 2, IsUnit w  ∧ 
      1-2*pairModeErrC*(r:ℝ)^(-(1/1100:ℝ)) ≤ 
        ‖normalizedLower (particleR (r+s+t) s) w (gradeEmbed (WithLp.ofLp y))‖^2 := by
  obtain ⟨R₁,hR₁,hW⟩:=wickPrimitive_bound_eventual C₀ hC
  obtain ⟨R₂,hR₂⟩:=primitive_correlation_eventual
  obtain ⟨R₃,hR₃⟩:=pairMode_index_window
  have hc:0 < pairModeErrC:=by unfold pairModeErrC; positivity
  obtain ⟨R₄,hR₄⟩:=pairMode_pow_cutoff (1/1100) (4*pairModeErrC) (by norm_num) (by positivity)
  refine ⟨R₁+R₂+R₃+R₄+1,by omega,?_⟩
  intro r s t hr hrs hst hs x y z hx hy hz he
  let p:ℕ:=2*r
  let q:ℕ:=2*s
  let L:ℝ:=(p:ℝ)^(1/1000:ℝ)/20
  have hr0:0 < r:=by omega
  have hp:2 ≤ p:=by dsimp [p]; omega
  have hq:0 < q:=by dsimp [q]; omega
  have hpq:p ≤ q:=by dsimp [p,q]; omega
  have hpp:0 < (p:ℝ):=by positivity
  have hqq:0 < (q:ℝ):=by positivity
  obtain ⟨hL,hL',hL0,hLJ,hLq⟩:=hR₃ p q (by dsimp [p]; omega) hpq
  obtain ⟨i,hiq,hil,hiu,hiE⟩:=hR₂ (r:=r) (s:=s) (t:=t) (by omega) hrs hst x y z hx hy hz he L (by simpa only [L,p,Nat.cast_mul,Nat.cast_ofNat] using hL) (by simpa only [L,p,Nat.cast_mul,Nat.cast_ofNat] using hL')
  have hi0:0 < (i:ℝ):=lt_of_lt_of_le (by positivity) hil
  have hi:1 ≤ i:=by exact_mod_cast (show 0 < (i:ℝ) from hi0)
  have hiJ:i ≤ wickJ q:=by exact_mod_cast (hiu.trans hLJ)
  have hiq':2*i ≤ q:=by
    have h:(2:ℝ)*i ≤ q:=by
      change 6*L ≤ (q:ℝ) at hLq
      linarith only [hiu,hLq]
    exact_mod_cast h
  obtain ⟨i₀,hi₀,hw⟩:=hW r s t (by omega) hrs hst hs x y z hx hy hz he
  let w:=leadingPairForm (particleR (r+s+t) s) (gradeEmbed (WithLp.ofLp y)) i₀
  let μ:=‖normalizedLower (particleR (r+s+t) s) w (gradeEmbed (WithLp.ofLp y))‖^2
  let τ:=wickTau q μ
  have hμ:0 ≤ μ:=by unfold μ; positivity
  have hτ:0 < τ:=by
    unfold τ wickTau
    have hh:(1/2:ℝ) ≤ max (1/2) (max (Real.sqrt μ) μ):=le_max_left _ _
    linarith only [hh,Real.rpow_nonneg (show 0 ≤ (q:ℝ) by positivity) (-(1/100:ℝ))]
  have hWW:=hw i hi hiJ
  change ‖primitiveProjection (2*(r+s+t)) i (primitiveGramPower (WithLp.ofLp y) i)‖^2 ≤ 
    (2*particleR (r+s+t) s*τ)^i/(i.factorial:ℝ) at hWW
  rw [pairMode_middle_normalization (r:=r) (s:=s) (t:=t) hr0] at hWW
  have hbound:=pairMode_primitive_upper (WithLp.ofLp y) hq (show 2*q ≤ 2*(r+s+t) by dsimp [q]; omega) hiq' τ hτ.le hWW
  have hcorr:Real.exp (-200*Real.log ((p:ℝ)+2)^2) ≤ primitiveE (WithLp.ofLp y) i:=by
    simpa only [p,Nat.cast_mul,Nat.cast_ofNat] using hiE
  have hτbound:Real.exp (-200*Real.log ((p:ℝ)+2)^2)≤τ^i*Real.exp ((i:ℝ)^2/q):=hcorr.trans hbound
  have hlarge:=hR₄ r (by omega)
  refine ⟨w,leadingPairForm_unit _ _ _,?_⟩
  change _≤μ
  exact pairMode_numeric_endpoint hr0 (by dsimp [p]; omega : r≤p) hp hpq hμ hil hiu hlarge hτbound

end
end YangEvenCuts
