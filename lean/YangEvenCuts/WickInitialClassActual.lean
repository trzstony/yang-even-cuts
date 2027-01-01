import YangEvenCuts.WickInitialMembership

namespace YangEvenCuts
open scoped BigOperators
section
variable {r s t:ℕ}
local notation "n" => r+s+t
local notation "d" => 2*(r+s+t)
local notation "q" => 2*s
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)
local notation "R₁" => particleR n r
local notation "R₂" => particleR n s
local notation "R₃" => particleR n t
local notation "K" => transferConstant d (2*r) (2*s) (2*t) R₁ R₂ R₃
local notation "u" => concentrationU r K
local notation "σ" => concentrationSigma r K

theorem wickInitial_class_actual (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume d (2*r) (2*s) (2*t):ℂ))
    (i₀:Fin (Module.finrank ℂ (HilbertForm d 2))) (hi₀:i₀.val=0)
    (α:ℝ) (hα:0≤α) (hu:2*α*Real.sqrt R₂≤u)
    (hsmall:2*α*Real.sqrt R₂*(10016*concentrationConstant*σ)≤1)
    (hHsmall:16/(oneBodyGamma (slotFraction n r) (slotFraction n t))^2*α^2≤1)
    (hbig:Real.exp 5≤(q:ℝ)) (hbig':24*Real.exp 1≤(q:ℝ))
    (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) (j:ℕ) (hj:j≤wickJ q) :
    let f:=gradeEmbed (WithLp.ofLp y)
    let w₀:=leadingPairForm R₂ f i₀
    let μ:=‖normalizedLower R₂ w₀ f‖^2
    WickTestClass q (wickJ q) (wickM q) j (wickPhysicalTests (slotFraction n s) α R₂ μ w₀) f := by
  dsimp only
  have hq:2≤q:=by omega
  have hlarge':600002≤((2*s:ℕ):ℝ)^(1/1000:ℝ):=by push_cast; exact hlarge
  have hj₀:1≤wickJ q:=(wickStableNumeric hq hlarge').1
  apply wickTestClass_grade_initial q (wickJ q) (wickM q) j hq hj₀ hj hlarge' _ y hy
  intro Q hQ
  have hh:=wickInitial_tests_explicit hr hrs hst x y z hx hy hz he i₀ hi₀ α hα hu hsmall hHsmall hbig hbig' Q hQ
  push_cast
  exact hh

end
end YangEvenCuts
