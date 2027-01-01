import YangEvenCuts.EnvelopeStirling
import YangEvenCuts.EnvelopeTransferMax

namespace YangEvenCuts

theorem stirlingGeom_bounds (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t) :
    (r:ℝ)/2≤stirlingGeom r s t ∧ stirlingGeom r s t≤3*(r:ℝ) := by
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hrs' : (r:ℝ)≤s := by exact_mod_cast hrs
  have hst' : (s:ℝ)≤t := by exact_mod_cast hst
  have hs' : 0<(s:ℝ) := hr'.trans_le hrs'
  have ht' : 0<(t:ℝ) := hs'.trans_le hst'
  have h₁ : (1/2:ℝ)≤(s:ℝ)/((r:ℝ)+s) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have h₂ : (1/2:ℝ)≤(t:ℝ)/((t:ℝ)+r) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have h₃ : (1:ℝ)≤((r:ℝ)+s+t)/((s:ℝ)+t) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have h₄ : (s:ℝ)/((r:ℝ)+s)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₅ : (t:ℝ)/((t:ℝ)+r)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₆ : ((r:ℝ)+s+t)/((s:ℝ)+t)≤3/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he : stirlingGeom r s t =
      2*(r:ℝ)*((s:ℝ)/((r:ℝ)+s))*((t:ℝ)/((t:ℝ)+r))*(((r:ℝ)+s+t)/((s:ℝ)+t)) := by
    unfold stirlingGeom
    field_simp [show (r:ℝ)+s≠0 by positivity,show (s:ℝ)+t≠0 by positivity,show (t:ℝ)+r≠0 by positivity]
    <;> ring
  rw [he]
  constructor
  · have hh := mul_le_mul h₁ h₂ (by norm_num : 0≤(1/2:ℝ)) (by positivity : 0≤(s:ℝ)/((r:ℝ)+s))
    have h := mul_le_mul hh h₃ (by norm_num : 0≤(1:ℝ)) (by positivity : 0≤(s:ℝ)/((r:ℝ)+s)*((t:ℝ)/((t:ℝ)+r)))
    have h' := mul_le_mul_of_nonneg_left h (show 0≤2*(r:ℝ) by positivity)
    linarith only [h']
  · have hh := mul_le_mul h₄ h₅ (by positivity : 0≤(t:ℝ)/((t:ℝ)+r)) (by norm_num : 0≤(1:ℝ))
    have h := mul_le_mul hh h₆ (by positivity : 0≤((r:ℝ)+s+t)/((s:ℝ)+t)) (by norm_num : 0≤(1:ℝ)*(1:ℝ))
    have h' := mul_le_mul_of_nonneg_left h (show 0≤2*(r:ℝ) by positivity)
    linarith only [h']

theorem envelope_yang_ratio_exact (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t) :
    weightedEnvelope r s t/yang r s t =
      Real.sqrt (stirlingGeom r s t)*Real.exp (stirlingRatioError r s t) := by
  have hp : 0<stirlingGeom r s t := by
    unfold stirlingGeom
    positivity
  have h := logEnvelope_yang_exact r s t hr hs ht
  have he := congrArg Real.exp h
  rw [Real.exp_log (div_pos (weightedEnvelope_pos _ _ _) (yang_pos _ _ _)),Real.exp_add,
    show (1/2:ℝ)*Real.log (stirlingGeom r s t)=Real.log (stirlingGeom r s t)/2 by ring,
    ← Real.log_sqrt hp.le,Real.exp_log (Real.sqrt_pos.2 hp)] at he
  exact he

theorem envelope_yang_ratio_bounds (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t) :
    Real.exp (-3)*Real.sqrt ((r:ℝ)/2)≤weightedEnvelope r s t/yang r s t ∧
    weightedEnvelope r s t/yang r s t≤Real.exp 4*Real.sqrt (3*(r:ℝ)) := by
  have hs : 0<s := hr.trans_le hrs
  have ht : 0<t := hs.trans_le hst
  rw [envelope_yang_ratio_exact r s t hr hs ht,mul_comm (Real.sqrt _)]
  obtain ⟨h₁,h₂⟩ := stirlingGeom_bounds r s t hr hrs hst
  obtain ⟨h₃,h₄⟩ := stirlingRatioError_bounds r s t hr hs ht
  exact ⟨mul_le_mul (Real.exp_le_exp.mpr h₃) (Real.sqrt_le_sqrt h₁) (Real.sqrt_nonneg _) (Real.exp_pos _).le,
    mul_le_mul (Real.exp_le_exp.mpr h₄) (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _) (Real.exp_pos _).le⟩

theorem transferConstant_ordered_sqrt_bound (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (hUpper:∀ a b c:ℕ, maximalVolumeSq (2*(a+b+c)) (2*a) (2*b) (2*c)≤weightedEnvelope a b c) :
    transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t) (particleR (r+s+t) r)
      (particleR (r+s+t) s) (particleR (r+s+t) t)≤Real.exp 4*Real.sqrt (3*(r:ℝ)) := by
  have hs : 0<s := hr.trans_le hrs
  have ht : 0<t := hs.trans_le hst
  apply (transferConstant_le_envelope r s t hr hs ht hUpper).trans
  apply (div_le_div_of_nonneg_left (weightedEnvelope_pos _ _ _).le (yang_pos _ _ _) (maxVolume_yang_lower _ _ _)).trans
  exact (envelope_yang_ratio_bounds r s t hr hrs hst).2

end YangEvenCuts
