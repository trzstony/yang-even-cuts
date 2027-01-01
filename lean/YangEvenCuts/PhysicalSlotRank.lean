import YangEvenCuts.PhysicalSlotBundle
import YangEvenCuts.PairGramRankBound

namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable local instance realHilbertPSR (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteHilbertPSR (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)
section
variable {r s t:ℕ}
local notation "n" => r+s+t
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)

set_option maxHeartbeats 250000 in
set_option maxRecDepth 4096 in
theorem physical_slot_rank (R₁ R₂ R₃ u:ℝ) (hu:0<u) (hR:∀ j,0<physicalSlotR R₁ R₂ R₃ j)
    (hRu:∀ j,u≤8*Real.sqrt (physicalSlotR R₁ R₂ R₃ j))
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (h:∀ w:Form d 2,IsUnit w →
       ‖directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ (u/2) ((Real.sqrt 3)⁻¹ • realThreeVec x y z)‖*
       ‖directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ (-(u/2)) ((Real.sqrt 3)⁻¹ • realThreeVec x y z)‖≤2)
    (j:Fin 3) (i:Fin (Module.finrank ℂ (HilbertForm d 2))) (hi : 0 < i.val) :
    (pairGram_symmetric (physicalSlotR R₁ R₂ R₃ j) (physicalSlot x y z j)).eigenvalues rfl i≤(10000/u)^2 := by
  let R := physicalSlotR R₁ R₂ R₃ j
  let f := physicalSlot x y z j
  have hf : ‖f‖=1 := physicalSlot_norm x y z hx hy hz j
  apply pairGram_second_eigenvalue R u (hR j) hu (hRu j) f hf _ i hi
  apply contraction_error_all R (32/u) (640/u^2) (by positivity) (by positivity) f
  intro w hw
  exact (physical_slot_concentration_bundle w R₁ R₂ R₃ u hu hR hRu x y z hx hy hz (h w hw) j).2.2

end
end YangEvenCuts
