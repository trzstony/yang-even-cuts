import YangEvenCuts.PhysicalConcentrationProduct
import YangEvenCuts.PhysicalMomentAssembly

/-! Lemma 4.2's exponential bound and second/fourth centered moment bounds
at an actual complex maximizing exterior triple, before bounding K_* by W/F. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
noncomputable local instance realHilbertPCM (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteHilbertPCM (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)
section
variable {r s t:ℕ}
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem maximizing_triple_centered_moments (w:Form d 2) (hw:IsUnit w)
    (R₁ R₂ R₃ a:ℝ) (hR₁:0<R₁) (hR₂:0<R₂) (hR₃:0<R₃) (ha:0<a)
    (h₁:2*a/Real.sqrt R₁≤orderedRadius) (h₂:2*a/Real.sqrt R₂≤orderedRadius)
    (h₃:2*a/Real.sqrt R₃≤orderedRadius)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t))
    (u:ℝ) (hu:0<u)
    (hur:u/2≤narrowRadius a (Real.sqrt (8*transferConstant d (2*r) (2*s) (2*t) R₁ R₂ R₃))/(16*Real.exp 1))
    (j:Fin 3) :
    let p := threeGramWeights w x y z j
    let q := fun i => threeGramRates (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ j i-physicalCenter w R₁ R₂ R₃ x y z
    (∑ i,p i*Real.exp (u*|q i|))≤24 ∧
    (∑ i,p i*(q i)^2)≤48/u^2 ∧
    (∑ i,p i*(q i)^4)≤576/u^4 := by
  apply directGram_joint_moments (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ u hu x y z hx hy hz
  exact physical_concentration_product (r:=r) (s:=s) (t:=t) w hw R₁ R₂ R₃ a
    hR₁ hR₂ hR₃ ha h₁ h₂ h₃ x y z hx hy hz he (u/2) (by rw [abs_of_nonneg (by positivity)]; exact hur)

end
end YangEvenCuts
