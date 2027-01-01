import YangEvenCuts.PairCentralCenter
import YangEvenCuts.PairCentralNumeric
import YangEvenCuts.PairCentralNormalize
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

theorem pairCentral_u_bound (hr:0<r) (hrs:r≤s) (hst:s≤t) :
    (1/(88*concentrationConstant))*(r:ℝ)^(1/5:ℝ)≤
      concentrationU r K*(r:ℝ)^(-(1/1200:ℝ))/8 := by
  have hc:=concentrationConstant_pos
  have hu:=concentrationU_pos hr K actual_K_ge_one
  have hσ:=pairMode_sigma_quarter r s t hr hrs hst
  have hs:=concentrationU_inv_scale hr K actual_K_ge_one
  have hr0:0<(r:ℝ):=by positivity
  have hr1:1≤(r:ℝ):=by exact_mod_cast (show 1≤r by omega)
  have h1:(concentrationU r K)⁻¹≤11*concentrationConstant*(r:ℝ)^(-(1/4:ℝ)):=by
    change (concentrationU r K)⁻¹=concentrationConstant*σ at hs
    rw [hs]; nlinarith only [mul_le_mul_of_nonneg_left hσ hc.le]
  have h2: (r:ℝ)^(1/4:ℝ)/(11*concentrationConstant)≤concentrationU r K:=by
    have hp:0<(r:ℝ)^(1/4:ℝ):=by positivity
    rw [Real.rpow_neg hr0.le] at h1
    rw [←div_eq_mul_inv] at h1
    apply (div_le_iff₀ (show 0<11*concentrationConstant by positivity)).mpr
    have hh: (r:ℝ)^(1/4:ℝ) ≤ (11*concentrationConstant)*concentrationU r K:=by
      have h: (concentrationU r K)⁻¹*(r:ℝ)^(1/4:ℝ) ≤ 11*concentrationConstant:=(le_div_iff₀ hp).mp h1
      have hh := mul_le_mul_of_nonneg_right h hu.le
      rw [mul_comm (concentrationU r K)⁻¹, mul_assoc,inv_mul_cancel₀ hu.ne',mul_one] at hh
      exact hh
    simpa [mul_comm] using hh
  calc
    _ ≤ (1/(88*concentrationConstant))*(r:ℝ)^(1/4-1/1200:ℝ):=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (by positivity)
    _ = ((r:ℝ)^(1/4:ℝ)/(11*concentrationConstant))*(r:ℝ)^(-(1/1200:ℝ))/8:=by
      rw [div_eq_mul_inv,show (1/4-1/1200:ℝ)=1/4+ -(1/1200:ℝ) by ring,Real.rpow_add hr0]
      ring
    _ ≤ _:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr0.le _)) (by norm_num)

set_option maxHeartbeats 300000 in
theorem pairCentral_actual_tail (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t))
    (w:Form d 2) (hw:IsUnit w)
    (hm:|physicalCenter w R₁ R₂ R₃ x y z-1|≤(r:ℝ)^(-(1/1200:ℝ))/8)
    (j:Fin 3) (hRi:(physicalSlotR R₁ R₂ R₃ j)⁻¹≤(r:ℝ)^(-(1/1200:ℝ))/8) :
    ‖physicalSlot x y z j-pairCentralProj (twoFormLower w) (physicalSlotR R₁ R₂ R₃ j)
      ((r:ℝ)^(-(1/1200:ℝ))) (physicalSlot x y z j)‖^2≤
      24*Real.exp (-((1/(88*concentrationConstant))*(r:ℝ)^(1/5:ℝ))) := by
  let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
  let R:=physicalSlotR R₁ R₂ R₃ j
  let f:=physicalSlot x y z j
  let m:=physicalCenter w R₁ R₂ R₃ x y z
  have hR:=actual_slotR_pos hr hrs hst j
  have heps:0<eps:=by unfold eps; positivity
  have heps1:eps≤1:=by
    unfold eps
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤r by omega)) (by norm_num)
  have hu:=concentrationU_pos hr K actual_K_ge_one
  have hM:= (maximizing_triple_concentration hr hrs hst x y z hx hy hz he w hw j).1
  have hM':∑ i,spectralWeights (twoFormLower w) f i*Real.exp (concentrationU r K*
      |spectralRate (twoFormLower w) i/Real.sqrt R-m|)≤24:=by
    fin_cases j <;> exact hM
  have ht:=pairCentral_tail (twoFormLower w) R eps m (concentrationU r K) f hR heps heps1 hRi hm hu.le hM'
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  linarith only [pairCentral_u_bound hr hrs hst]
end
end YangEvenCuts
