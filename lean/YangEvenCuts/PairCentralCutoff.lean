import YangEvenCuts.PairCentralActual
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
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
local notation "σ" => concentrationSigma r K

theorem pairCentral_Rinv (hr:0<r) (hrs:r≤s) (hst:s≤t) (j:Fin 3) :
    (physicalSlotR R₁ R₂ R₃ j)⁻¹≤(3/2:ℝ)*(r:ℝ)⁻¹ := by
  have h:=actual_slotR_lower hr hrs hst j
  have hr0:0<(r:ℝ):=by positivity
  calc
    _ ≤ (2*(r:ℝ)/3)⁻¹:=inv_anti₀ (by positivity) h
    _ = _:=by field_simp

set_option maxHeartbeats 400000 in
theorem pairCentral_center_rate (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t))
    (w:Form d 2) (hw:IsUnit w)
    (hmid:1-2*pairModeErrC*(r:ℝ)^(-(1/1100:ℝ))≤‖normalizedLower R₂ w (gradeEmbed (WithLp.ofLp y))‖^2) :
    |physicalCenter w R₁ R₂ R₃ x y z-1|≤
      (2*pairModeErrC+1+176*concentrationConstant)*(r:ℝ)^(-(1/1100:ℝ)) := by
  have h:=pairCentral_center_actual hr hrs hst x y z hx hy hz he w hw _ (by unfold pairModeErrC; positivity) hmid
  have hr1:1≤(r:ℝ):=by exact_mod_cast (show 1≤r by omega)
  have hp:(r:ℝ)⁻¹≤(r:ℝ)^(-(1/1100:ℝ)):=by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hc:=mul_le_mul_of_nonneg_left (pairMode_sigma_rate r s t hr hrs hst) (show 0≤16*concentrationConstant by have := concentrationConstant_pos; linarith)
  linarith only [h,hp,hc]
end

theorem pairCentral_cutoff :
    ∃ N:ℕ,1≤N ∧
      ∀ r:ℕ,N≤r→
        0<r ∧
        (2*pairModeErrC+1+176*concentrationConstant)*(r:ℝ)^(-(1/1100:ℝ))≤(r:ℝ)^(-(1/1200:ℝ))/8 ∧
        (3/2:ℝ)*(r:ℝ)⁻¹≤(r:ℝ)^(-(1/1200:ℝ))/8 := by
  obtain ⟨N₁,h₁⟩:=pairCentral_rate_cutoff (2*pairModeErrC+1+176*concentrationConstant) (1/1100) (1/1200)
    (by have := concentrationConstant_pos; unfold pairModeErrC; positivity) (by norm_num) (by norm_num)
  obtain ⟨N₂,h₂⟩:=pairCentral_rate_cutoff (3/2) 1 (1/1200) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨N₁+N₂+1,by omega,?_⟩
  intro r hr
  obtain ⟨hr0,hc⟩:=h₁ r (by omega)
  obtain ⟨_,hi⟩:=h₂ r (by omega)
  rw [Real.rpow_neg_one] at hi
  exact ⟨hr0,hc,hi⟩

end YangEvenCuts
