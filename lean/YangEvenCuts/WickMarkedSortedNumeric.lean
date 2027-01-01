import YangEvenCuts.WickMarkedNumeric

namespace YangEvenCuts

theorem wickMarked_sort_moment {m s:ℕ} (hm:32≤m) (hs:0<s) (hsm:s≤m)
    {lam:ℝ} (hl:0≤lam) :
    (Real.exp 1*(lam+1/(s:ℝ)))^s ≤ (2:ℝ)^m*(wickFamilyBeta m lam)^s/4 := by
  have hm0:0<(m:ℝ):=by positivity
  have hs0:0<(s:ℝ):=by positivity
  have hm1:32≤(m:ℝ):=by exact_mod_cast hm
  have hsm':(s:ℝ)≤m:=by exact_mod_cast hsm
  have hratio:1≤(m:ℝ)/s:=(le_div_iff₀ hs0).mpr (by simpa)
  have hβ:0<wickFamilyBeta m lam:=wickFamilyBeta_pos (by omega) hl
  have hle:Real.exp 1*(lam+1/(s:ℝ))≤wickFamilyBeta m lam*((m:ℝ)/s):=by
    unfold wickFamilyBeta
    have h:lam+1/(s:ℝ)≤(lam+1/(m:ℝ))*((m:ℝ)/s):=by
      rw [add_mul]
      have he:1/(m:ℝ)*((m:ℝ)/s)=1/s:=by field_simp
      rw [he]
      linarith [le_mul_of_one_le_right hl hratio]
    calc
      _ ≤ Real.exp 1*((lam+1/(m:ℝ))*((m:ℝ)/s)):=by gcongr
      _ ≤ _:=by nlinarith [Real.exp_pos 1,mul_nonneg (show 0≤lam+1/(m:ℝ) by positivity) (show 0≤(m:ℝ)/s by positivity)]
  have hratioexp:(m:ℝ)/s≤Real.exp ((m:ℝ)/s/Real.exp 1):=by
    have hh:=Real.exp_one_mul_le_exp (x:=(m:ℝ)/s/Real.exp 1)
    have he:Real.exp 1*((m:ℝ)/s/Real.exp 1)=(m:ℝ)/s:=by field_simp
    rwa [he] at hh
  have hp:((m:ℝ)/s)^s≤Real.exp ((m:ℝ)/Real.exp 1):=by
    calc
      _ ≤ (Real.exp ((m:ℝ)/s/Real.exp 1))^s:=pow_le_pow_left₀ (by positivity) hratioexp _
      _ = _:=by rw [←Real.exp_nat_mul]; congr 1; field_simp
  have he: (8/3:ℝ)≤Real.exp 1:=by linarith [Real.exp_one_gt_d9]
  have hlog:1/2≤Real.log 2:=by
    have hh:=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh
    exact hh
  have hmexp:Real.exp ((m:ℝ)/Real.exp 1)≤(2:ℝ)^m/4:=by
    have hE: (m:ℝ)/Real.exp 1≤(m:ℝ)*(3/8:ℝ):=by
      apply (div_le_iff₀ (Real.exp_pos 1)).mpr
      nlinarith [mul_le_mul_of_nonneg_left he (show 0≤(m:ℝ) by positivity)]
    have hsum:(m:ℝ)/Real.exp 1+(m:ℝ)/8≤(m:ℝ)*Real.log 2:=by
      nlinarith [mul_le_mul_of_nonneg_left hlog (show 0≤(m:ℝ) by positivity)]
    have h₄:4≤Real.exp ((m:ℝ)/8):=by linarith [Real.add_one_le_exp ((m:ℝ)/8)]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    calc
      _ ≤ Real.exp ((m:ℝ)/Real.exp 1)*Real.exp ((m:ℝ)/8):=by gcongr
      _ = Real.exp ((m:ℝ)/Real.exp 1+(m:ℝ)/8):=(Real.exp_add _ _).symm
      _ ≤ Real.exp ((m:ℝ)*Real.log 2):=Real.exp_le_exp.mpr hsum
      _ = _:=by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  calc
    _ ≤ (wickFamilyBeta m lam*((m:ℝ)/s))^s:=pow_le_pow_left₀ (by positivity) hle _
    _ = (wickFamilyBeta m lam)^s*((m:ℝ)/s)^s:=mul_pow _ _ _
    _ ≤ (wickFamilyBeta m lam)^s*((2:ℝ)^m/4):=mul_le_mul_of_nonneg_left (hp.trans hmexp) (by positivity)
    _ = _:=by ring

theorem wickMarked_delta_small {q:ℕ} (hq:2≤q) (hbig:600002≤(q:ℝ)^(1/1000:ℝ)) :
    wickDelta q*(wickM q:ℝ)^(wickM q)≤1/4 := by
  obtain ⟨hm,hmq⟩:=wickMarked_m_range hq hbig
  let m:=wickM q
  have hq1:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  have hq0:0<(q:ℝ):=by positivity
  have hm0:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hmq':(m:ℝ)≤q:=hmq.trans ((Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (1/20:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have hlog:Real.log (m:ℝ)≤1000*(q:ℝ)^(1/1000:ℝ):=by
    have h:=Real.log_le_log hm0 hmq'
    have h':=Real.log_le_rpow_div (show 0≤(q:ℝ) by positivity) (show (0:ℝ)<1/1000 by norm_num)
    linarith
  have hh:(m:ℝ)*Real.log m≤(q:ℝ)^(1/16:ℝ)/2:=by
    calc
      _ ≤ (q:ℝ)^(1/20:ℝ)*(1000*(q:ℝ)^(1/1000:ℝ)):=by gcongr
      _ = 1000*(q:ℝ)^(51/1000:ℝ):=by rw [←mul_assoc,mul_comm ((q:ℝ)^(1/20:ℝ)) 1000,mul_assoc,←Real.rpow_add hq0]; norm_num
      _ ≤ ((q:ℝ)^(1/1000:ℝ)/2)*(q:ℝ)^(51/1000:ℝ):=by gcongr; linarith
      _ = (q:ℝ)^(52/1000:ℝ)/2:=by rw [div_mul_eq_mul_div,←Real.rpow_add hq0]; norm_num
      _ ≤ _:=div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)) (by norm_num)
  have hq8:8≤(q:ℝ)^(1/16:ℝ):=by
    have h:=Real.rpow_le_rpow_of_exponent_le hq1 (show (1/1000:ℝ)≤1/16 by norm_num)
    linarith
  change Real.exp (-(q:ℝ)^(1/16:ℝ))*(m:ℝ)^m≤1/4
  have hepow:(m:ℝ)^m=Real.exp ((m:ℝ)*Real.log m):=by rw [Real.exp_nat_mul,Real.exp_log hm0]
  rw [hepow,←Real.exp_add]
  have h₄:4≤Real.exp ((q:ℝ)^(1/16:ℝ)/2):=by linarith [Real.add_one_le_exp ((q:ℝ)^(1/16:ℝ)/2)]
  calc
    _ ≤ Real.exp (-((q:ℝ)^(1/16:ℝ)/2)):=Real.exp_le_exp.mpr (by linarith)
    _ ≤ _:=by rw [Real.exp_neg,←one_div]; exact (div_le_div_iff_of_pos_left (by norm_num) (Real.exp_pos _) (by norm_num)).mpr h₄

end YangEvenCuts
