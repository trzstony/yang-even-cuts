import YangEvenCuts.VolumeMaximum
import YangEvenCuts.PhysicalOrderTransfer

/-! Identifying the shifted-volume hypothesis with the exact maximum
F of the manuscript (F is the square of maxVolume). -/
namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable local instance realMaxHilbert (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance realMaxHilbertFinite (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)

theorem maxVolume_nonneg {d k l m:ℕ} (hk:k≤d) (hl:l≤d) (hm:m≤d) :
    0≤maxVolume d k l m := by
  obtain ⟨p,_,hp⟩ := maxVolume_attained hk hl hm
  rw [← hp]
  exact norm_nonneg _

noncomputable def maximalVolumeSq (d k l m:ℕ) : ℝ := (maxVolume d k l m)^2

theorem shiftedVolumeBilin_max_bound {d k l m:ℕ} (h:k+l+m=d)
    (M:ℝ) (hM:0<M) (z:HilbertForm d m) (hz:‖z‖=1)
    (x:HilbertForm d k) (y:HilbertForm d l) :
    |shiftedVolumeBilin h M z x y|≤(maxVolume d k l m/M)*‖x‖*‖y‖ := by
  have hn := maxVolume_nonneg (d:=d) (k:=k) (l:=l) (m:=m) (by omega) (by omega) (by omega)
  by_cases hx:x=0
  · subst x; simp
  by_cases hy:y=0
  · subst y; simp
  let x' := ‖x‖⁻¹ • x
  let y' := ‖y‖⁻¹ • y
  have hx0 : 0<‖x‖ := norm_pos_iff.mpr hx
  have hy0 : 0<‖y‖ := norm_pos_iff.mpr hy
  have hx' : ‖x'‖=1 := by
    dsimp [x']; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hx0.le),inv_mul_cancel₀ hx0.ne']
  have hy' : ‖y'‖=1 := by
    dsimp [y']; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hy0.le),inv_mul_cancel₀ hy0.ne']
  have hh := maxVolume_upper (by omega : k≤d) (by omega : l≤d) (by omega : m≤d) x' y' z hx' hy' hz
  have h' : |shiftedVolumeBilin h M z x' y'|≤maxVolume d k l m/M := by
    rw [shiftedVolumeBilin_apply,abs_div,abs_of_nonneg hM.le]
    apply div_le_div_of_nonneg_right _ hM.le
    exact (Complex.abs_re_le_norm _).trans hh
  have hx'' : ‖x‖ • x'=x := by dsimp [x']; rw [smul_smul,mul_inv_cancel₀ hx0.ne',one_smul]
  have hy'' : ‖y‖ • y'=y := by dsimp [y']; rw [smul_smul,mul_inv_cancel₀ hy0.ne',one_smul]
  have he : shiftedVolumeBilin h M z x y=‖x‖*‖y‖*shiftedVolumeBilin h M z x' y' := by
    calc
      _ = shiftedVolumeBilin h M z (‖x‖ • x') (‖y‖ • y') := by rw [hx'',hy'']
      _ = _ := by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]; ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤‖x‖*‖y‖)]
  calc
    _ ≤ (‖x‖*‖y‖)*(maxVolume d k l m/M) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by ring

/-- Slot exponential comparison with exactly F_shift/F as in K_*;
no additional shifted-volume assumption remains. -/
theorem physical_slot_transfer_maximum {n k l m:ℕ} (w:Form (2*n) 2) (hw:IsUnit w)
    (hbase:k+l+m=2*n) (R₁ R₂ C u:ℝ) (hR₁:0<R₁) (hR₂:0<R₂) (hC:0≤C)
    (hM:0<maxVolume (2*n) k l m)
    (hu₁:u/Real.sqrt R₁∈Set.Icc 0 orderedRadius) (hu₂:u/Real.sqrt R₂∈Set.Icc 0 orderedRadius)
    (z:HilbertForm (2*n) m) (hz:‖z‖=1)
    (hK:∀ h q:ℕ, 2*h+q=l →
      (R₁/R₂)^h * maximalVolumeSq (2*n) (2*h+k) q m/maximalVolumeSq (2*n) k l m≤C)
    (x:HilbertForm (2*n) k) :
    expGramQuad (twoFormLower w) (gradeEmbed (WithLp.ofLp
      (bilinRiesz (shiftedVolumeBilin hbase (maxVolume (2*n) k l m) z) x))) (u/Real.sqrt R₂)≤
      8*C*expGramQuad (twoFormLower w) (gradeEmbed (WithLp.ofLp x)) (u/Real.sqrt R₁) := by
  apply physical_slot_exponential_transfer w hw hbase _ R₁ R₂ C u hR₁ hR₂ hC hu₁ hu₂ z _ x
  intro h q he
  let K := maxVolume (2*n) (2*h+k) q m/maxVolume (2*n) k l m
  have hN := maxVolume_nonneg (d:=2*n) (k:=2*h+k) (l:=q) (m:=m) (by omega) (by omega) (by omega)
  refine ⟨K,div_nonneg hN hM.le,?_,?_⟩
  · have hh := hK h q he
    unfold maximalVolumeSq at hh
    dsimp [K]
    rw [div_pow (maxVolume (2*n) (2*h+k) q m) (maxVolume (2*n) k l m),← mul_div_assoc]
    exact hh
  · exact shiftedVolumeBilin_max_bound (by omega) _ hM z hz

end YangEvenCuts
