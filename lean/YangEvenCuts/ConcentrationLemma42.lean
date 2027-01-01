import YangEvenCuts.PhysicalConcentrationEndpoint
import YangEvenCuts.ConcentrationSigmaBounds

/-! The three conclusions of Lemma 4.2, on an actual maximizing triple.
The slot weights represent the physical spectral expectation and the
pair Gram is in conjugated coordinates (see PairGramMatrixBridge). -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
noncomputable local instance realHilbertCL42 (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteHilbertCL42 (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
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
local notation "σ" => concentrationSigma r K

set_option maxHeartbeats 300000 in
set_option maxRecDepth 4096 in
theorem maximizing_triple_concentration (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t))
    (w:Form d 2) (hw:IsUnit w) (j:Fin 3) :
    let p := threeGramWeights w x y z j
    let m := physicalCenter w R₁ R₂ R₃ x y z
    let q := fun i => threeGramRates (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ j i-m
    let A := normalizedLower (physicalSlotR R₁ R₂ R₃ j) w
    let f := physicalSlot x y z j
    (∑ i,p i*Real.exp (u*|q i|))≤24 ∧
    |‖A f‖-m|≤16*concentrationConstant*σ ∧
    ∀ i:Fin (Module.finrank ℂ (HilbertForm d 2)), 0 < i.val →
      (pairGram_symmetric (physicalSlotR R₁ R₂ R₃ j) f).eigenvalues rfl i≤
        (10000*concentrationConstant)^2*σ^2 := by
  have hK : 1≤K := actual_K_ge_one
  have h := physical_slot_concentration_bundle w R₁ R₂ R₃ u (concentrationU_pos hr K hK)
    (actual_slotR_pos hr hrs hst)
    (fun j => concentrationU_le_R hr K hK _ (actual_slotR_lower hr hrs hst j))
    x y z hx hy hz (maximizing_triple_product_at_scale hr hrs hst x y z hx hy hz he w hw) j
  have hh := concentration_scale_constants hr K hK
  refine ⟨h.1, ?_, ?_⟩
  · rw [← hh.1]
    exact h.2.1
  · intro i hi
    rw [← hh.2]
    exact maximizing_triple_pair_rank_bound hr hrs hst x y z hx hy hz he j i hi

end
end YangEvenCuts
