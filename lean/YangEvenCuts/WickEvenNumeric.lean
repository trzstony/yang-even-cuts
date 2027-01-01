import YangEvenCuts.WickSwapNumeric
import YangEvenCuts.WickMarkedNumeric

namespace YangEvenCuts
open scoped BigOperators

theorem wickEven_perp_family_numeric {q j:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (hj:j≤wickJ q) :
    8*Real.exp 1*(16*(j:ℝ)*(q:ℝ)^(-(1/3:ℝ))+
      4*(j:ℝ)^2/(wickM q:ℝ))≤(q:ℝ)^(-(1/25:ℝ)) := by
  let x:ℝ:=q
  have hx:1≤x:=by dsimp [x]; exact_mod_cast (show 1≤q by omega)
  have hx0:0<x:=by positivity
  have hJ:(wickJ q:ℝ)≤x^(1/1000:ℝ):=Nat.floor_le (by positivity)
  have hj':(j:ℝ)≤x^(1/1000:ℝ):=(by exact_mod_cast hj : (j:ℝ)≤(wickJ q:ℝ)).trans hJ
  have hm: x^(1/20:ℝ)/2≤(wickM q:ℝ):=by
    have hf: x^(1/20:ℝ)<(wickM q:ℝ)+1:=Nat.lt_floor_add_one _
    have hp:x^(1/1000:ℝ)≤x^(1/20:ℝ):=Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    have hbig:600002≤x^(1/1000:ℝ):=hlarge
    linarith
  have hmp:0<(wickM q:ℝ):=(by positivity : 0<x^(1/20:ℝ)/2).trans_le hm
  have h1:16*(j:ℝ)*x^(-(1/3:ℝ))≤16*x^(1/1000-1/3:ℝ):=by
    calc
      _ ≤ 16*x^(1/1000:ℝ)*x^(-(1/3:ℝ)):=by gcongr
      _ = _:=by rw [mul_assoc,←Real.rpow_add hx0]; congr 1 <;> ring
  have h2:4*(j:ℝ)^2/(wickM q:ℝ)≤8*x^(-(48/1000:ℝ)):=by
    calc
      _ ≤ 4*(x^(1/1000:ℝ))^2/(x^(1/20:ℝ)/2):=by gcongr
      _ = _:=by
        rw [pow_two,←Real.rpow_add hx0,div_div_eq_mul_div]
        have he:x^(1/1000+1/1000:ℝ)/x^(1/20:ℝ)=x^(-(48/1000:ℝ)):=by rw [←Real.rpow_sub hx0]; congr 1 <;> ring
        calc
          _ = 8*(x^(1/1000+1/1000:ℝ)/x^(1/20:ℝ)):=by ring
          _ = _:=by rw [he] 
  have h3: x^(1/1000-1/3:ℝ)≤x^(-(48/1000:ℝ)):=Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he:Real.exp 1≤3:=by linarith [Real.exp_one_lt_d9]
  calc
    _ ≤ 8*3*(16*x^(-(48/1000:ℝ))+8*x^(-(48/1000:ℝ))):=by
      apply mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) (add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))) h2)
      · positivity
      · norm_num
    _ = 576*x^(-(48/1000:ℝ)):=by ring
    _ ≤ x^(1/1000:ℝ)*x^(-(48/1000:ℝ)):=by gcongr; linarith
    _ = x^(-(47/1000:ℝ)):=by rw [←Real.rpow_add hx0]; congr 1 <;> ring
    _ ≤ _:=Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

end YangEvenCuts
