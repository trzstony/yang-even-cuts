import YangEvenCuts.WickSwapNumeric
import YangEvenCuts.WickContinuationNumeric

namespace YangEvenCuts
open scoped BigOperators

theorem v3Inverse_two_numeric {p q k:ℕ} (hp2:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ))
    (B:ℝ) (hB:(q:ℝ)/4≤B) (hBupper:B≤3*(q:ℝ))
    (hk:2≤k) (hkJ:k≤2*wickJ p) (he:Even k) :
    wickT B (wickJ p) 2*wickDelta p+
    (∑ h∈Finset.Icc 1 2,(2*(wickJ p:ℝ))^h*wickT B (wickJ p) (k-h)*wickT B (wickJ p) (2-h))/
      wickT B (wickJ p) k≤Real.sqrt (q:ℝ)*(p:ℝ)^(-(1/4:ℝ)) := by
  let J:=wickJ p
  let x:ℝ:=p
  have hx:1≤x:=by dsimp [x]; exact_mod_cast (show 1≤p by omega)
  have hx0:0<x:=by positivity
  have hJ:1≤J:=(wickStableNumeric hp2 hlarge).1
  have hB0:0<B:=by
    have hq0:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    linarith
  have hT:0<wickT B J k:=wickT_pos hB0 hJ _
  have hp (a c:ℝ) (h:a≤c):x^a≤x^c:=Real.rpow_le_rpow_of_exponent_le hx h
  have hJr:(J:ℝ)≤x^(1/1000:ℝ):=Nat.floor_le (by positivity)
  have hbig:600002≤x^(1/1000:ℝ):=hlarge
  have hJ1:1≤(J:ℝ):=by exact_mod_cast hJ
  have hB':x/4≤B:=by
    have hpq':(p:ℝ)≤q:=by exact_mod_cast hpq
    dsimp [x]
    linarith
  obtain ⟨_,hs,_⟩:=wickSwap_numeric_terms hx hB' hJr hbig
  have h1:=wickDrop_one_even hB0 hJ (a:=k) (by omega) hkJ he
  have h2:=wickDrop_two_bound hB0 hJ hk hkJ
  have hsum:(∑ h∈Finset.Icc 1 2,(2*(J:ℝ))^h*wickT B J (k-h)*wickT B J (2-h))/wickT B J k
      =6*(J:ℝ)^2*wickDrop B J k 1+4*(J:ℝ)^2*wickDrop B J k 2:=by
    rw [show Finset.Icc 1 2=({1,2}:Finset ℕ) by decide]
    simp [wickT_one,wickT_zero,wickDrop]
    ring
  have hh:(18*(J:ℝ)^3+4*(J:ℝ)^2)*Real.sqrt ((J:ℝ)/B)≤1:=by
    have H:(3*(J:ℝ)^2)*(8*(J:ℝ)*Real.sqrt ((J:ℝ)/B))≤1:=by
      calc
        _ ≤ 3*(J:ℝ)^2*x^(-(9/20:ℝ)):=mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ 3*(x^(1/1000:ℝ))^2*x^(-(9/20:ℝ)):=by gcongr
        _ ≤ x^(1/1000:ℝ)*(x^(1/1000:ℝ))^2*x^(-(9/20:ℝ)):=by gcongr; linarith
        _ = x^(3/1000-9/20:ℝ):=by rw [pow_two,←Real.rpow_add hx0,←Real.rpow_add hx0,←Real.rpow_add hx0]; congr 1 <;> ring
        _ ≤ x^0:=hp _ _ (by norm_num)
        _ = _:=Real.rpow_zero _
    have hn:18*(J:ℝ)^3+4*(J:ℝ)^2≤24*(J:ℝ)^3:=by nlinarith [mul_nonneg (sub_nonneg.mpr hJ1) (sq_nonneg (J:ℝ))]
    calc
      _ ≤ 24*(J:ℝ)^3*Real.sqrt ((J:ℝ)/B):=mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)
      _ = _:=by ring
      _ ≤ _:=H
  have hsum1:(∑ h∈Finset.Icc 1 2,(2*(J:ℝ))^h*wickT B J (k-h)*wickT B J (2-h))/wickT B J k≤1:=by
    rw [hsum]
    calc
      _ ≤ 6*(J:ℝ)^2*(3*(J:ℝ)*Real.sqrt ((J:ℝ)/B))+4*(J:ℝ)^2*Real.sqrt ((J:ℝ)/B):=by gcongr
      _ = _:=by ring
      _ ≤ _:=hh
  have hq0:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have hq1:(p:ℝ)≤q:=by exact_mod_cast hpq
  have hδ':wickDelta p≤x⁻¹:=by
    have hl:Real.log x≤1000*x^(1/1000:ℝ):=by
      have :=Real.log_le_rpow_div hx0.le (show (0:ℝ)<1/1000 by norm_num)
      linarith
    have hlog:Real.log x≤x^(1/16:ℝ):=by
      calc
        _≤1000*x^(1/1000:ℝ):=hl
        _≤x^(1/1000:ℝ)*x^(1/1000:ℝ):=by gcongr; linarith
        _=x^(2/1000:ℝ):=by rw [←Real.rpow_add hx0]; norm_num
        _≤_:=hp _ _ (by norm_num)
    unfold wickDelta
    change Real.exp (-(x^(1/16:ℝ)))≤x⁻¹
    rw [←Real.exp_log hx0,←Real.exp_neg]
    apply Real.exp_le_exp.mpr
    rw [Real.exp_log hx0]
    linarith
  have hroot:Real.sqrt B≤2*Real.sqrt (q:ℝ):=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hq0.le]
    linarith
  have hs:4≤x^(3/4:ℝ):=by linarith [hp (1/1000) (3/4) (by norm_num)]
  have hscale:2*x⁻¹≤x^(-(1/4:ℝ))/2:=by
    have hh:=mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr hx0.le)
    rw [←Real.rpow_neg_one,←Real.rpow_add hx0] at hh
    norm_num at hh
    rw [Real.rpow_neg_one] at hh
    linarith
  have hδ:wickT B J 2*wickDelta p≤Real.sqrt (q:ℝ)*x^(-(1/4:ℝ))/2:=by
    rw [wickT_two]
    calc
      _≤(2*Real.sqrt (q:ℝ))*x⁻¹:=mul_le_mul hroot hδ' (by unfold wickDelta; positivity) (by positivity)
      _=Real.sqrt (q:ℝ)*(2*x⁻¹):=by ring
      _≤_:=by linarith [mul_le_mul_of_nonneg_left hscale (Real.sqrt_nonneg (q:ℝ))]
  have hlarge2:2≤x^(1/4:ℝ):=by linarith [hp (1/1000) (1/4) (by norm_num)]
  have hrel:2≤Real.sqrt (q:ℝ)*x^(-(1/4:ℝ)):=by
    calc
      _≤x^(1/4:ℝ):=hlarge2
      _=Real.sqrt x*x^(-(1/4:ℝ)):=by rw [Real.sqrt_eq_rpow,←Real.rpow_add hx0]; norm_num
      _≤_:=mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq1) (by positivity)
  change _≤Real.sqrt (q:ℝ)*x^(-(1/4:ℝ))
  linarith only [hδ,hsum1,hrel]

end YangEvenCuts
