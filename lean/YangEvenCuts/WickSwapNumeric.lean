import YangEvenCuts.WickSwapCost
import YangEvenCuts.WickStableNumeric

namespace YangEvenCuts
open scoped BigOperators

theorem wickB_bounds {q S μ:ℝ} (hq:1≤q) (hS₁:q/4≤S) (hS₂:S≤q/2)
    (hμ:0≤μ) (hμ₂:μ≤2) :
    q/4≤2*S*wickTau q μ ∧ 2*S*wickTau q μ≤3*q := by
  have hS:0≤S:=by linarith
  have hτ₁:1/2≤wickTau q μ:=by unfold wickTau; linarith [le_max_left (1/2:ℝ) (max (Real.sqrt μ) μ),Real.rpow_nonneg (show 0≤q by linarith) (-(1/100:ℝ))]
  have hτ₂:wickTau q μ≤3:=by
    have hs:Real.sqrt μ≤2:=Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have hpow:q^(-(1/100:ℝ))≤1:=by
      calc
        _ ≤ q^0:=Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
        _ = 1:=Real.rpow_zero _
    unfold wickTau
    linarith [max_le (by norm_num : (1/2:ℝ)≤2) (max_le hs hμ₂),hpow]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hτ₁ hS,mul_le_mul_of_nonneg_left hτ₂ hS]

theorem wickSwap_numeric_terms {q:ℝ} (hq:1≤q) {B:ℝ} (hB:q/4≤B) {J:ℕ}
    (hJ:(J:ℝ)≤q^(1/1000:ℝ)) (hbig:600002≤q^(1/1000:ℝ)) :
    72*(J:ℝ)^4/B≤q^(-(9/20:ℝ)) ∧
    8*(J:ℝ)*Real.sqrt ((J:ℝ)/B)≤q^(-(9/20:ℝ)) ∧
    64*(J:ℝ)^3/B≤q^(-(9/20:ℝ)) := by
  have hq0:0<q:=by linarith
  have hB0:0<B:=by linarith
  have hp (a c:ℝ) (h:a≤c):q^a≤q^c:=Real.rpow_le_rpow_of_exponent_le hq h
  have hs (C e:ℝ) (hC:0≤C) (hCb:C≤q^(1/1000:ℝ)) (he:e+1/1000≤ -(9/20:ℝ)) :
      C*q^e≤q^(-(9/20:ℝ)):=by
    calc
      _ ≤ q^(1/1000:ℝ)*q^e:=by gcongr
      _ = q^(e+1/1000:ℝ):=by rw [←Real.rpow_add hq0]; congr 1 <;> ring
      _ ≤ _:=hp _ _ he
  have hp4:(q^(1/1000:ℝ))^4=q^(4/1000:ℝ):=by rw [←Real.rpow_natCast,←Real.rpow_mul hq0.le]; norm_num
  have hp3:(q^(1/1000:ℝ))^3=q^(3/1000:ℝ):=by rw [←Real.rpow_natCast,←Real.rpow_mul hq0.le]; norm_num
  have hratio:(J:ℝ)/B≤4*q^(1/1000-1:ℝ):=by
    calc
      _ ≤ q^(1/1000:ℝ)/(q/4):=by gcongr
      _ = _:=by rw [Real.rpow_sub hq0,Real.rpow_one]; ring
  have hsqrt:Real.sqrt ((J:ℝ)/B)≤2*q^((1/1000-1)/2:ℝ):=by
    apply (Real.sqrt_le_sqrt hratio).trans_eq
    rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),show Real.sqrt 4=2 by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤4),Real.sqrt_nonneg 4],Real.sqrt_eq_rpow,←Real.rpow_mul hq0.le]
    congr 1 <;> ring
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ 72*(q^(1/1000:ℝ))^4/(q/4):=by gcongr
      _ = 288*q^(4/1000-1:ℝ):=by rw [hp4,Real.rpow_sub hq0,Real.rpow_one]; ring
      _ ≤ _:=hs 288 _ (by norm_num) (by linarith) (by norm_num)
  · calc
      _ ≤ 8*q^(1/1000:ℝ)*(2*q^((1/1000-1)/2:ℝ)):=by gcongr
      _ = 16*q^(1/1000+(1/1000-1)/2:ℝ):=by rw [Real.rpow_add hq0]; ring
      _ ≤ _:=hs 16 _ (by norm_num) (by linarith) (by norm_num)
  · calc
      _ ≤ 64*(q^(1/1000:ℝ))^3/(q/4):=by gcongr
      _ = 256*q^(3/1000-1:ℝ):=by rw [hp3,Real.rpow_sub hq0,Real.rpow_one]; ring
      _ ≤ _:=hs 256 _ (by norm_num) (by linarith) (by norm_num)

theorem wickSwap_numeric_sum {q:ℕ} (hq:2≤q) (hbig:600002≤(q:ℝ)^(1/1000:ℝ))
    {B:ℝ} (hB:(q:ℝ)/4≤B) {a c:ℕ}
    (ha:a≤2*wickJ q) (hc:c≤2*wickJ q) (he:Even a) :
    2*(∑ h∈Finset.Icc 1 (min a c),wickSwapTerm B (wickJ q) a c h)≤(q:ℝ)^(-(2/5:ℝ)) := by
  obtain ⟨hJ,hJq,_,_⟩:=wickStableNumeric hq hbig
  have hq1:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  have hq0:0<(q:ℝ):=by positivity
  have hB0:0<B:=by linarith
  have hJr:(wickJ q:ℝ)≤(q:ℝ)^(1/1000:ℝ):=Nat.floor_le (by positivity)
  obtain ⟨h₁,h₂,h₃⟩:=wickSwap_numeric_terms hq1 hB hJr hbig
  have hM:(q:ℝ)^(-(9/20:ℝ))≤1:=by
    rw [←Real.rpow_zero (q:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  have hpoint:=wickSwapTerm_uniform hB0 hJ ha hc he (h₃.trans hM) _ h₁ h₂ h₃
  have hcard: (Finset.Icc 1 (min a c)).card≤2*wickJ q:=by rw [Nat.card_Icc]; omega
  have hcard':((Finset.Icc 1 (min a c)).card:ℝ)≤2*(wickJ q:ℝ):=by exact_mod_cast hcard
  calc
    _ ≤ 2*(∑ h∈Finset.Icc 1 (min a c),(q:ℝ)^(-(9/20:ℝ))):=by
      gcongr with h hh
      have hm:=Finset.mem_Icc.mp hh
      exact hpoint h hm.1 (hm.2.trans (min_le_left _ _)) (hm.2.trans (min_le_right _ _))
    _ = 2*((Finset.Icc 1 (min a c)).card:ℝ)*(q:ℝ)^(-(9/20:ℝ)):=by simp; ring
    _ ≤ 4*(wickJ q:ℝ)*(q:ℝ)^(-(9/20:ℝ)):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ ≤ 4*(q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(-(9/20:ℝ)):=by gcongr
    _ ≤ (q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(-(9/20:ℝ)):=by gcongr; linarith
    _ = (q:ℝ)^(2/1000-9/20:ℝ):=by rw [←Real.rpow_add hq0,←Real.rpow_add hq0]; congr 1 <;> ring
    _ ≤ _:=Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)

end YangEvenCuts
