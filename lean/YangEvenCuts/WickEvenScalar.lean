import YangEvenCuts.WickEvenNumeric

namespace YangEvenCuts
open scoped BigOperators

theorem wickEven_leading_numeric {q S μ x y:ℝ} (hq:1≤q) (hS1:q/4≤S) (hS2:S≤q/2)
    (hμ:0≤μ) (hμ2:μ≤2) (hx:0≤x) (hy:0≤y)
    (hxy:x^2+y^2≤2*S*(μ+q^(-(1/6:ℝ)))) :
    (x+q^(1/4:ℝ))^2+(y+q^(1/4:ℝ))^2≤2*S*(μ+21*q^(-(1/6:ℝ))) := by
  have hq0:0<q:=by linarith
  have hδ:q^(-(1/6:ℝ))≤1:=by
    calc
      _ ≤ q^0:=Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
      _ = _:=Real.rpow_zero _
  have hsum:x^2+y^2≤3*q:=by
    calc
      _ ≤ 2*S*(μ+q^(-(1/6:ℝ))):=hxy
      _ ≤ 2*(q/2)*(2+1):=by gcongr
      _ = _:=by ring
  have hp:(q^(1/2:ℝ))^2=q:=by rw [pow_two,←Real.rpow_add hq0]; norm_num
  have hbound:x≤2*q^(1/2:ℝ) ∧ y≤2*q^(1/2:ℝ):=by
    constructor <;> apply le_of_sq_le_sq _ (by positivity) <;> rw [mul_pow,hp] <;>
      nlinarith [sq_nonneg x,sq_nonneg y]
  have hq4:(q^(1/4:ℝ))^2=q^(1/2:ℝ):=by rw [pow_two,←Real.rpow_add hq0]; norm_num
  have hp3:q^(1/2:ℝ)*q^(1/4:ℝ)=q^(3/4:ℝ):=by rw [←Real.rpow_add hq0]; norm_num
  have hr:q^(1/2:ℝ)≤q^(3/4:ℝ):=Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
  have hcross:2*x*q^(1/4:ℝ)+2*y*q^(1/4:ℝ)+2*(q^(1/4:ℝ))^2≤10*q^(3/4:ℝ):=by
    rw [hq4]
    have hh:=mul_le_mul_of_nonneg_right (add_le_add hbound.1 hbound.2) (show 0≤q^(1/4:ℝ) by positivity)
    nlinarith only [hh,hp3,hr]
  have hscale:10*q^(3/4:ℝ)≤2*S*(20*q^(-(1/6:ℝ))):=by
    calc
      _ ≤ 10*q^(5/6:ℝ):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq (by norm_num)) (by norm_num)
      _ = 2*(q/4)*(20*q^(-(1/6:ℝ))):=by
        have he:q^(5/6:ℝ)=q*q^(-(1/6:ℝ)):=by conv_lhs=>rw [show (5/6:ℝ)=1+(-(1/6:ℝ)) by norm_num,Real.rpow_add hq0,Real.rpow_one]
        rw [he]; ring
      _ ≤ _:=by gcongr
  nlinarith only [hxy,hcross,hscale]

theorem wickEven_perp_norm_numeric {q j B F T:ℝ} (hq:1≤q) (hj:0<j)
    (hB:q/4≤B) (hF:0<F) (hT:0≤T) (hFT:B*T^2<j*F^2) :
    (2*T*q^(1/3:ℝ)/F)^2≤16*j*q^(-(1/3:ℝ)) := by
  have hq0:0<q:=by linarith
  have h1:q*T^2≤4*j*F^2:=by
    nlinarith only [mul_le_mul_of_nonneg_right hB (sq_nonneg T),hFT]
  have hp:(q^(1/3:ℝ))^2=q^(2/3:ℝ):=by rw [pow_two,←Real.rpow_add hq0]; norm_num
  have he:q*q^(-(1/3:ℝ))=q^(2/3:ℝ):=by
    calc
      _ = q^(1:ℝ)*q^(-(1/3:ℝ)):=by rw [Real.rpow_one]
      _ = _:=by rw [←Real.rpow_add hq0]; congr 1 <;> ring
  rw [div_pow,mul_pow,mul_pow,hp]
  apply (div_le_iff₀ (sq_pos_of_pos hF)).mpr
  have hh:=mul_le_mul_of_nonneg_right h1 (show 0≤q^(-(1/3:ℝ)) by positivity)
  rw [←he]
  nlinarith only [hh]

end YangEvenCuts
