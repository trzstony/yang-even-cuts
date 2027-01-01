import YangEvenCuts.HessianDiagonalization
import YangEvenCuts.RealConcentrationAssembly

namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable local instance realHilbertDGAC (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteHilbertDGAC (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)
section
variable {r s t:ℕ}
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)
local notation "H" => RealThreeSum X Y Z

set_option maxHeartbeats 250000 in
set_option maxRecDepth 4096 in
theorem directGram_analytic_concentration (w:Form d 2) (R₁ R₂ R₃:ℝ)
    (S:H→ₗ[ℝ] H) (ξ:H) (hξ:‖ξ‖=1) (hS:S.IsSymmetric) (htop:S ξ=ξ)
    (hgap:∀ p:H, ⟪ξ,p⟫_ℝ=0 → ⟪p,S p⟫_ℝ≤‖p‖^2/2)
    (hSbound:∀ p:H, ‖S p‖≤‖p‖)
    (a C:ℝ) (ha:0<a) (hC:1≤C)
    (hweighted:∀ v∈Set.Icc 0 a,∀ p:H,
      ‖directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ v (S p)‖≤
        C*‖directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ v p‖)
    (u:ℝ) (hu:|u|≤narrowRadius a C/(16*Real.exp 1)) :
    ‖directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ u ξ‖*
    ‖directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ (-u) ξ‖≤2 := by
  have Hb := directGramExp_basis_action (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃
  have Hs := directGramExp_symmetric (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃
  generalize hP : directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ = P at *
  generalize hb : directGramBasis (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ = b at Hb
  generalize hd : directGramRates (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ = rates at Hb
  exact real_spectral_concentration (E:=H) b rates P Hb Hs S ξ hξ hS htop hgap hSbound
    a C ha hC hweighted u hu
end
end YangEvenCuts
