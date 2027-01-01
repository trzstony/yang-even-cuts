import YangEvenCuts.WickSwapNumeric
import YangEvenCuts.WickContinuationNumeric

namespace YangEvenCuts
open scoped BigOperators

theorem wickInverse_two_numeric {q k:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (B:ℝ) (hB:(q:ℝ)/4≤B) (hBupper:B≤3*(q:ℝ))
    (hk:2≤k) (hkJ:k≤2*wickJ q) (he:Even k) :
    wickT B (wickJ q) 2*wickDelta q+
    (∑ h∈Finset.Icc 1 2,(2*(wickJ q:ℝ))^h*wickT B (wickJ q) (k-h)*wickT B (wickJ q) (2-h))/
      wickT B (wickJ q) k≤(q:ℝ)^(1/4:ℝ) := by
  let J:=wickJ q
  let x:ℝ:=q
  have hx:1≤x:=by dsimp [x]; exact_mod_cast (show 1≤q by omega)
  have hx0:0<x:=by positivity
  have hJ:1≤J:=(wickStableNumeric hq hlarge).1
  have hB0:0<B:=by linarith
  have hT:0<wickT B J k:=wickT_pos hB0 hJ _
  have hp (a c:ℝ) (h:a≤c):x^a≤x^c:=Real.rpow_le_rpow_of_exponent_le hx h
  have hJr:(J:ℝ)≤x^(1/1000:ℝ):=Nat.floor_le (by positivity)
  have hbig:600002≤x^(1/1000:ℝ):=hlarge
  have hJ1:1≤(J:ℝ):=by exact_mod_cast hJ
  obtain ⟨_,hs,_⟩:=wickSwap_numeric_terms hx hB hJr hbig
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
  have hδ:wickT B J 2*wickDelta q≤1:=by
    have hl:Real.log x≤1000*x^(1/1000:ℝ):=by
      have :=Real.log_le_rpow_div hx0.le (show (0:ℝ)<1/1000 by norm_num)
      linarith
    have hlog:Real.log x≤x^(1/16:ℝ):=by
      calc
        _ ≤ 1000*x^(1/1000:ℝ):=hl
        _ ≤ x^(1/1000:ℝ)*x^(1/1000:ℝ):=by gcongr; linarith
        _ = x^(2/1000:ℝ):=by rw [←Real.rpow_add hx0]; norm_num
        _ ≤ _:=hp _ _ (by norm_num)
    have hδ':wickDelta q≤x⁻¹:=by
      unfold wickDelta
      change Real.exp (-(x^(1/16:ℝ)))≤x⁻¹
      rw [←Real.exp_log hx0,←Real.exp_neg]
      apply Real.exp_le_exp.mpr
      rw [Real.exp_log hx0]
      linarith
    have hx3:3≤x:=by have h:=hp (1/1000) 1 (by norm_num); rw [Real.rpow_one] at h; linarith
    have hsqrt:Real.sqrt B≤x:=Real.sqrt_le_iff.mpr ⟨hx0.le,by nlinarith [hBupper]⟩
    rw [wickT_two]
    calc
      _ ≤ x*x⁻¹:=mul_le_mul hsqrt hδ' (by unfold wickDelta; positivity) hx0.le
      _ = _:=mul_inv_cancel₀ hx0.ne'
  have hlarge2:2≤x^(1/4:ℝ):=by linarith [hp (1/1000) (1/4) (by norm_num)]
  exact (add_le_add hδ hsum1).trans (by norm_num; exact hlarge2)

end YangEvenCuts
