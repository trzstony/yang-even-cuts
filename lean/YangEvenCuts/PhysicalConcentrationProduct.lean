import YangEvenCuts.PhysicalConcentrationWeighted
import YangEvenCuts.HessianDiagonalization
import YangEvenCuts.DirectGramAnalyticConcentration
import YangEvenCuts.PhysicalNormalizedHessian

/-! At the maximizing triple the analytic concentration product
is bounded for the actual normalized direct-sum vector. -/
namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable local instance realHilbertPCProd (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteHilbertPCProd (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)
section
variable {r s t:ℕ}
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)
local notation "H" => RealThreeSum X Y Z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem physical_concentration_product (w:Form d 2) (hw:IsUnit w)
    (R₁ R₂ R₃ a:ℝ) (hR₁:0<R₁) (hR₂:0<R₂) (hR₃:0<R₃) (ha:0<a)
    (h₁:2*a/Real.sqrt R₁≤orderedRadius) (h₂:2*a/Real.sqrt R₂≤orderedRadius)
    (h₃:2*a/Real.sqrt R₃≤orderedRadius)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t))
    (u:ℝ) (hu:|u|≤narrowRadius a (Real.sqrt (8*transferConstant d (2*r) (2*s) (2*t) R₁ R₂ R₃))/(16*Real.exp 1)) :
    ‖directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ u ((Real.sqrt 3)⁻¹ • realThreeVec x y z)‖*
    ‖directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ (-u) ((Real.sqrt 3)⁻¹ • realThreeVec x y z)‖≤2 := by
  have hM := maxVolume_pos r s t
  have hK := transferConstant_ge_one d (2*r) (2*s) (2*t) R₁ R₂ R₃ hM
  have hC : 1≤Real.sqrt (8*transferConstant d (2*r) (2*s) (2*t) R₁ R₂ R₃) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    linarith
  have Hs := physical_normalized_hessian (r:=r) (s:=s) (t:=t) x y z hx hy hz he
  have Hw := physical_concentration_weighted_norm (r:=r) (s:=s) (t:=t) w hw R₁ R₂ R₃ a
    hR₁ hR₂ hR₃ h₁ h₂ h₃ x y z hx hy hz
  generalize hSg : volumeHessian (r:=r) (s:=s) (t:=t) (maxVolume d (2*r) (2*s) (2*t)) x y z = S at Hs Hw
  generalize hCg : Real.sqrt (8*transferConstant d (2*r) (2*s) (2*t) R₁ R₂ R₃)=c at hC Hw hu
  generalize hξg : (Real.sqrt 3)⁻¹ • realThreeVec x y z = ξ at Hs ⊢
  obtain ⟨hξ,hS,htop,hgap,hbound⟩ := Hs
  exact directGram_analytic_concentration (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃
    S ξ hξ hS htop hgap hbound a c ha hC Hw u hu

end
end YangEvenCuts
