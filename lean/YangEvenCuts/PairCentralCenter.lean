import YangEvenCuts.PairModeEndpoint
import YangEvenCuts.PairAffineFrame
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

theorem pairKappa_ratio {n m:ℕ} (hm:0<m) (hmn:m<n) :
    pairKappa n m/particleR n m=1+((n:ℝ)-m)⁻¹ := by
  have hn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hm':0<(m:ℝ):=by exact_mod_cast hm
  have hmn':(m:ℝ)<n:=by exact_mod_cast hmn
  have hd:0<(n:ℝ)-m:=by linarith
  unfold pairKappa particleR
  have he:1-(m:ℝ)/n=((n:ℝ)-m)/n:=by field_simp
  rw [he]
  field_simp

theorem pairCentral_center_scalar (a m e δ z:ℝ) (ha:0≤a)
    (he:0≤e) (hd:0≤δ) (hz:0≤z)
    (ha₁:1-e≤a^2) (ha₂:a^2≤1+δ) (hc:|a-m|≤z) :
    |m-1|≤e+δ+z := by
  have hl:1-e≤a:=by
    by_cases h:1≤a
    · linarith
    · nlinarith [mul_nonneg ha (show 0≤1-a by linarith)]
  have hu:a≤1+δ:=by nlinarith [sq_nonneg (a-1)]
  have hh:=abs_le.mp hc
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem pairCentral_middle_cap {r s t:ℕ} (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (w:Form (2*(r+s+t)) 2) (hw:IsUnit w) (y:HilbertForm (2*(r+s+t)) (2*s)) (hy:‖y‖=1) :
    ‖normalizedLower (particleR (r+s+t) s) w (gradeEmbed (WithLp.ofLp y))‖^2≤1+(r:ℝ)⁻¹ := by
  have hn:0<r+s+t:=by omega
  have hs:0<s:=by omega
  have hR:=actual_slotR_pos hr hrs hst (1:Fin 3)
  change 0<particleR (r+s+t) s at hR
  have hy':IsUnit (WithLp.ofLp y):=by unfold IsUnit; rw [←hilbertForm_normSq,hy,one_pow]
  have hh:‖twoFormLower w (gradeEmbed (WithLp.ofLp y))‖^2≤pairKappa (r+s+t) s:=
    (pairAffine_physical hn (by omega) (by omega) w hw (WithLp.ofLp y) hy').2.2
  rw [normalizedLower_norm _ hR,div_pow,Real.sq_sqrt hR.le]
  apply (div_le_div_of_nonneg_right hh hR.le).trans
  rw [pairKappa_ratio hs (by omega)]
  apply add_le_add_right
  apply inv_anti₀ (by positivity)
  push_cast
  linarith [show 0≤(t:ℝ) by positivity]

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

set_option maxHeartbeats 300000 in
theorem pairCentral_center_actual (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t))
    (w:Form d 2) (hw:IsUnit w) (e:ℝ) (he0:0≤e)
    (hmid:1-e≤‖normalizedLower R₂ w (gradeEmbed (WithLp.ofLp y))‖^2) :
    |physicalCenter w R₁ R₂ R₃ x y z-1|≤e+(r:ℝ)⁻¹+16*concentrationConstant*σ := by
  have h := (maximizing_triple_concentration hr hrs hst x y z hx hy hz he w hw (1:Fin 3)).2.1
  let a:=‖normalizedLower R₂ w (gradeEmbed (WithLp.ofLp y))‖
  let m:=physicalCenter w R₁ R₂ R₃ x y z
  change |a-m|≤16*concentrationConstant*σ at h
  exact pairCentral_center_scalar a m e _ _ (norm_nonneg _) he0 (by positivity)
    ((abs_nonneg _).trans h) hmid (pairCentral_middle_cap hr hrs hst w hw y hy) h

end
end YangEvenCuts
