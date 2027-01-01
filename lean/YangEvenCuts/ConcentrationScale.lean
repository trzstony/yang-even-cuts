import YangEvenCuts.TransferConstant
import YangEvenCuts.CoshResidualAssembly
import YangEvenCuts.ConcentrationStrip

/-! Select the absolute concentration scale in §4. The least particle
normalization is at least 2r/3, even for highly unequal cuts. -/
namespace YangEvenCuts

theorem particleR_order {r s t:ℕ} (hrs:r≤s) (hst:s≤t) (hr:0<r) :
    (2*(r:ℝ)/3≤particleR (r+s+t) r) ∧
    particleR (r+s+t) r≤particleR (r+s+t) s ∧
    particleR (r+s+t) s≤particleR (r+s+t) t := by
  have hn : (0:ℝ)<(r:ℝ)+s+t := by positivity
  have hrs' : (r:ℝ)≤s := by exact_mod_cast hrs
  have hst' : (s:ℝ)≤t := by exact_mod_cast hst
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  simp only [particleR,Nat.cast_add]
  constructor
  · have hratio : (r:ℝ)/((r:ℝ)+s+t)≤1/3 := by
      apply (div_le_iff₀ hn).mpr
      linarith
    nlinarith only [mul_le_mul_of_nonneg_left hratio hr'.le]
  constructor
  · have h : (s:ℝ)*(1-(s:ℝ)/((r:ℝ)+s+t))-(r:ℝ)*(1-(r:ℝ)/((r:ℝ)+s+t)) =
      ((s:ℝ)-r)*t/((r:ℝ)+s+t) := by field_simp; ring
    have hp : 0≤((s:ℝ)-r)*t/((r:ℝ)+s+t) := by positivity
    linarith
  · have h : (t:ℝ)*(1-(t:ℝ)/((r:ℝ)+s+t))-(s:ℝ)*(1-(s:ℝ)/((r:ℝ)+s+t)) =
      ((t:ℝ)-s)*r/((r:ℝ)+s+t) := by field_simp; ring
    have hp : 0≤((t:ℝ)-s)*r/((r:ℝ)+s+t) := by positivity
    linarith

noncomputable def concentrationA (r:ℕ) : ℝ := orderedRadius*Real.sqrt (2*(r:ℝ)/3)/2

theorem concentrationA_pos {r:ℕ} (hr:0<r) : 0<concentrationA r := by
  unfold concentrationA
  have h : 0<(r:ℝ) := by exact_mod_cast hr
  exact div_pos (mul_pos orderedRadius_pos (Real.sqrt_pos.2 (by linarith))) (by norm_num)

theorem concentrationA_radius {r:ℕ} (hr:0<r) (R:ℝ) (hR:2*(r:ℝ)/3≤R) :
    2*concentrationA r/Real.sqrt R≤orderedRadius := by
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hR' : 0<R := by linarith
  apply (div_le_iff₀ (Real.sqrt_pos.2 hR')).mpr
  unfold concentrationA
  have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR) orderedRadius_pos.le
  linarith

theorem concentration_narrow_bound (K:ℝ) (hK:1≤K) :
    1+Real.log (Real.sqrt (8*K))≤3*(1+Real.log K) := by
  have hk : 0<K := by linarith
  have h8 : 0<(8:ℝ) := by norm_num
  rw [Real.log_sqrt (by positivity),Real.log_mul h8.ne' hk.ne']
  have hlog := Real.log_nonneg hK
  have hlog8 : Real.log 8≤3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num at h ⊢
    linarith
  linarith


noncomputable def concentrationSigma (r:ℕ) (K:ℝ) : ℝ := (1+Real.log K)/Real.sqrt r

noncomputable def concentrationU (r:ℕ) (K:ℝ) : ℝ :=
  concentrationA r/(24*Real.exp 1*(1+Real.log K))

theorem concentrationU_pos {r:ℕ} (hr:0<r) (K:ℝ) (hK:1≤K) :
    0<concentrationU r K := by
  unfold concentrationU
  exact div_pos (concentrationA_pos hr)
    (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (by linarith [Real.log_nonneg hK]))

theorem concentrationU_inside {r:ℕ} (hr:0<r) (K:ℝ) (hK:1≤K) :
    concentrationU r K/2≤narrowRadius (concentrationA r) (Real.sqrt (8*K))/(16*Real.exp 1) := by
  have hk : 0<K := by linarith
  have hC : 1≤Real.sqrt (8*K) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlogC : 0≤Real.log (Real.sqrt (8*K)) := Real.log_nonneg hC
  have hlogK := Real.log_nonneg hK
  have h₁ : 0<48*Real.exp 1*(1+Real.log K) := by positivity
  have h₂ : 0<16*Real.exp 1*(1+Real.log (Real.sqrt (8*K))) := by positivity
  unfold concentrationU narrowRadius
  rw [div_div, div_div]
  have hden : 24*Real.exp 1*(1+Real.log K)*2=48*Real.exp 1*(1+Real.log K) := by ring
  have hden' : (1+Real.log (Real.sqrt (8*K)))*(16*Real.exp 1)=
      16*Real.exp 1*(1+Real.log (Real.sqrt (8*K))) := by ring
  rw [hden,hden']
  apply div_le_div_of_nonneg_left (concentrationA_pos hr).le h₂
  have hh := mul_le_mul_of_nonneg_left (concentration_narrow_bound K hK)
      (show 0≤16*Real.exp 1 by positivity)
  linarith

theorem concentrationU_inv_scale {r:ℕ} (hr:0<r) (K:ℝ) (hK:1≤K) :
    (concentrationU r K)⁻¹ =
      (48*Real.exp 1/(orderedRadius*Real.sqrt (2/3))) * concentrationSigma r K := by
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hlog : 0<1+Real.log K := by linarith [Real.log_nonneg hK]
  have hs : 0<Real.sqrt (2/3:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs' : 0<Real.sqrt (r:ℝ) := Real.sqrt_pos.2 hr'
  unfold concentrationU concentrationA concentrationSigma
  rw [show 2*(r:ℝ)/3=(2/3)*(r:ℝ) by ring,Real.sqrt_mul (by norm_num : 0≤(2/3:ℝ))]
  field_simp [orderedRadius_pos.ne',hs.ne',hs'.ne',hlog.ne']
  <;> ring

end YangEvenCuts
