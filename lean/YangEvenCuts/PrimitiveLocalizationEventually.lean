import YangEvenCuts.PrimitiveLocalizationEndpoint

namespace YangEvenCuts

set_option maxRecDepth 4096 in
/-- An explicit (intentionally non-optimal) universal cutoff for the
two quantitative tail estimates. -/
theorem primitive_localization_threshold :
    ∃ R:ℕ,∀ r:ℕ,R≤r→1000000≤2*r ∧ 20000*Real.exp 4≤Real.log (2*(r:ℝ)+2) := by
  let R:=⌈Real.exp (20000*Real.exp 4)⌉₊+1000000
  refine ⟨R,?_⟩
  intro r hr
  have hr0:1000000≤r:=by dsimp [R] at hr; omega
  have hceil:⌈Real.exp (20000*Real.exp 4)⌉₊≤r:=by
    change ⌈Real.exp (20000*Real.exp 4)⌉₊+1000000≤r at hr
    exact (Nat.le_add_right _ _).trans hr
  have he:Real.exp (20000*Real.exp 4)≤(r:ℝ):=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
  refine ⟨by omega,?_⟩
  apply (Real.le_log_iff_exp_le (by positivity)).2
  linarith [show 0≤(r:ℝ) by positivity]

theorem primitive_correlation_eventual :
    ∃ R:ℕ,∀ {r s t:ℕ}, R ≤ r → r ≤ s → s ≤ t →
      ∀ (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s))
      (z:HilbertForm (2*(r+s+t)) (2*t)),‖x‖=1→‖y‖=1→‖z‖=1→
      volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=
        (maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ)→
      ∀ L:ℝ,Real.log (2*(r:ℝ)+2)^3≤L→L≤(2*(r:ℝ))^((1:ℝ)/3)→
        ∃ i:ℕ,i≤2*s ∧ Real.exp (-4)*L/8≤(i:ℝ) ∧ (i:ℝ)≤3*L ∧
          Real.exp (-200*Real.log (2*(r:ℝ)+2)^2)≤primitiveE (WithLp.ofLp y) i := by
  obtain ⟨R,hR⟩:=primitive_localization_threshold
  refine ⟨R,?_⟩
  intro r s t hr hrs hst x y z hx hy hz he L hL hLp
  obtain ⟨h₁,h₂⟩:=hR r hr
  exact primitive_correlation_maximizing_triple h₁ hrs hst h₂ x y z hx hy hz he L hL hLp

end YangEvenCuts
