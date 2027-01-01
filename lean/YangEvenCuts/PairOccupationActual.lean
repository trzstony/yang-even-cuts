import YangEvenCuts.PairOccupationFrame
import YangEvenCuts.WickInitialEventual

namespace YangEvenCuts
section

theorem particleR_middle_bounds {r s t:ℕ} (hr:0<r) (hrs:r≤s) (hst:s≤t) :
    ((2*s:ℕ):ℝ)/4≤particleR (r+s+t) s ∧ particleR (r+s+t) s≤((2*s:ℕ):ℝ)/2 := by
  unfold particleR
  push_cast
  have hn:0<(r:ℝ)+s+t:=by positivity
  have hs:0≤(s:ℝ):=by positivity
  have hst':(s:ℝ)≤t:=by exact_mod_cast hst
  have hfrac: (s:ℝ)/((r:ℝ)+s+t)≤1/2:= (div_le_iff₀ hn).mpr (by linarith)
  have hfrac0:0≤(s:ℝ)/((r:ℝ)+s+t):=by positivity
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hfrac hs,mul_nonneg hs hfrac0]

theorem leadingPair_mu_le_two {r s t:ℕ} (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (y:Form (2*(r+s+t)) (2*s)) (hy:IsUnit y)
    (i₀:Fin (Module.finrank ℂ (HilbertForm (2*(r+s+t)) 2))) :
    ‖normalizedLower (particleR (r+s+t) s) (leadingPairForm (particleR (r+s+t) s) (gradeEmbed y) i₀) (gradeEmbed y)‖^2≤2 := by
  obtain ⟨hS,hS'⟩:=particleR_middle_bounds hr hrs hst
  have hq:0<((2*s:ℕ):ℝ):=by exact_mod_cast (show 0<2*s by omega)
  exact normalizedLower_occupation _ (by linarith) hS _ (leadingPairForm_unit _ _ _) y hy

end
end YangEvenCuts
