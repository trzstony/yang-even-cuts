import YangEvenCuts.PhysicalConcentrationMoments
import YangEvenCuts.PhysicalSlotRank
import YangEvenCuts.ConcentrationScaleUpper

/-! The concentration scale and actual maximizing triple, rather than
an assumed abstract spectral family. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
noncomputable local instance realHilbertPCE (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteHilbertPCE (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)
section
variable {r s t:ℕ}
local notation "n" => r+s+t
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)
local notation "R₁" => particleR n r
local notation "R₂" => particleR n s
local notation "R₃" => particleR n t
local notation "K" => transferConstant d (2*r) (2*s) (2*t) R₁ R₂ R₃
local notation "u" => concentrationU r K

theorem actual_slotR_lower (hr:0<r) (hrs:r≤s) (hst:s≤t) (j:Fin 3) :
    2*(r:ℝ)/3≤physicalSlotR R₁ R₂ R₃ j := by
  obtain ⟨h₁,h₂,h₃⟩ := particleR_order hrs hst hr
  fin_cases j
  · exact h₁
  · exact h₁.trans h₂
  · exact h₁.trans (h₂.trans h₃)

-- Keep the three scalar radius comparisons separate from the operator argument.
theorem actual_slotR_pos (hr:0<r) (hrs:r≤s) (hst:s≤t) (j:Fin 3) :
    0<physicalSlotR R₁ R₂ R₃ j := by
  have hh := actual_slotR_lower hr hrs hst j
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  linarith

theorem actual_K_ge_one : 1≤K :=
  transferConstant_ge_one _ _ _ _ _ _ _ (maxVolume_pos r s t)

set_option maxHeartbeats 300000 in
set_option maxRecDepth 4096 in
theorem maximizing_triple_product_at_scale (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t))
    (w:Form d 2) (hw:IsUnit w) :
    ‖directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ (u/2) ((Real.sqrt 3)⁻¹ • realThreeVec x y z)‖*
    ‖directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ (-(u/2)) ((Real.sqrt 3)⁻¹ • realThreeVec x y z)‖≤2 := by
  obtain ⟨h₁,h₂,h₃⟩ := particleR_order hrs hst hr
  have hR₁ : 0<R₁ := actual_slotR_pos hr hrs hst 0
  have hR₂ : 0<R₂ := actual_slotR_pos hr hrs hst 1
  have hR₃ : 0<R₃ := actual_slotR_pos hr hrs hst 2
  have hu : 0<u := concentrationU_pos hr K actual_K_ge_one
  exact physical_concentration_product (r:=r) (s:=s) (t:=t) w hw R₁ R₂ R₃ (concentrationA r)
    hR₁ hR₂ hR₃ (concentrationA_pos hr) (concentrationA_radius hr R₁ h₁)
    (concentrationA_radius hr R₂ (h₁.trans h₂)) (concentrationA_radius hr R₃ (h₁.trans (h₂.trans h₃)))
    x y z hx hy hz he (u/2) (by rw [abs_of_nonneg (by positivity)]; exact concentrationU_inside hr K actual_K_ge_one)

set_option maxHeartbeats 300000 in
set_option maxRecDepth 4096 in
theorem maximizing_triple_pair_rank_bound (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t))
    (j:Fin 3) (i:Fin (Module.finrank ℂ (HilbertForm d 2))) (hi : 0 < i.val) :
    (pairGram_symmetric (physicalSlotR R₁ R₂ R₃ j) (physicalSlot x y z j)).eigenvalues rfl i≤(10000/u)^2 := by
  exact physical_slot_rank R₁ R₂ R₃ u (concentrationU_pos hr K actual_K_ge_one)
    (actual_slotR_pos hr hrs hst)
    (fun j => concentrationU_le_R hr K actual_K_ge_one _ (actual_slotR_lower hr hrs hst j))
    x y z hx hy hz (maximizing_triple_product_at_scale hr hrs hst x y z hx hy hz he) j i hi

end
end YangEvenCuts
