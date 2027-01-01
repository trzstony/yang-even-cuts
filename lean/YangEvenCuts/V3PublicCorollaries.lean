import YangEvenCuts.V3SharpYangB26
import YangEvenCuts.SharpYangProportional
import YangEvenCuts.SharpYangPhysicalSupport
namespace YangEvenCuts
open scoped BigOperators ComplexOrder Matrix
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

/-- The unrestricted permutation range requires precisely the same absolute
lower threshold on each of the three half-degrees. -/
theorem sharp_yang_v3_range_iff (N a b c:ℕ):
    SharpYangV3Range N a b c↔N≤a∧N≤b∧N≤c := by
  constructor
  · rintro ⟨r,s,t,hR,hrs,hst,hperm⟩
    rcases hperm with H|H|H|H|H|H <;> rcases H with ⟨h1,h2,h3⟩ <;> omega
  · intro h
    obtain ⟨r,s,t,hrs,hst,hperm⟩:=three_sort a b c
    refine ⟨r,s,t,?_,hrs,hst,hperm⟩
    rcases hperm with H|H|H|H|H|H <;> rcases H with ⟨h1,h2,h3⟩ <;> omega

theorem sharp_yang_v3_range_proportional (N:ℕ) (η:ℝ) (hη:0<η):
    ∃ D:ℕ,∀ a b c:ℕ,D≤a+b+c→
      η*((a+b+c:ℕ):ℝ)≤a→η*((a+b+c:ℕ):ℝ)≤b→η*((a+b+c:ℕ):ℝ)≤c→
      SharpYangV3Range N a b c:=by
  obtain ⟨D,hD⟩:=exists_nat_ge ((N:ℝ)/η)
  refine ⟨D,?_⟩
  intro a b c hN ha hb hc
  have hN':(N:ℝ)/η≤((a+b+c:ℕ):ℝ):=hD.trans (Nat.cast_le.mpr hN)
  have h: (N:ℝ)≤η*((a+b+c:ℕ):ℝ):=by
    have H:=(div_le_iff₀ hη).mp hN'
    linarith
  apply (sharp_yang_v3_range_iff N a b c).mpr
  exact ⟨by exact_mod_cast h.trans ha,by exact_mod_cast h.trans hb,by exact_mod_cast h.trans hc⟩

theorem sharp_yang_v3_B26_proportional (η:ℝ) (hη:0<η):
    ∃ D:ℕ,∀ a b c:ℕ,D≤a+b+c→
    η*((a+b+c:ℕ):ℝ)≤a→η*((a+b+c:ℕ):ℝ)≤b→η*((a+b+c:ℕ):ℝ)≤c→
    2≤a→0<b→0<c→
    ∀ (ρ:Matrix (DetIndex (2*(a+b+c)) (2*a+2*b)) (DetIndex (2*(a+b+c)) (2*a+2*b)) ℂ)
      (hp:ρ.PosSemidef) (ht:ρ.trace=1) (j:TensorIndex (2*(a+b+c)) (2*a)),
      ((physicalCut_positive_trace (k:=2*a) (l:=2*b) ρ hp ht).1.isHermitian.eigenvalues j)≤B26Value a b c:=by
  obtain ⟨N,hN,H⟩:=sharp_yang_v3_B26
  obtain ⟨D,HD⟩:=sharp_yang_v3_range_proportional N η hη
  refine ⟨D,?_⟩
  intro a b c hD ha hb hc h2 hbp hcp ρ hp ht j
  exact (H a b c (HD a b c hD ha hb hc) h2 hbp hcp).1 ρ hp ht |>.2.2 j

end YangEvenCuts
