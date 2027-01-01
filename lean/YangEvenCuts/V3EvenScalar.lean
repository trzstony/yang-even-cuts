import YangEvenCuts.V3BaseEndpoint
import YangEvenCuts.WickEvenScalar
namespace YangEvenCuts

theorem v3Even_leading_numeric {p q S μ x y:ℝ} (hp:1≤p) (hq:1≤q)
    (hS1:q/4≤S) (hS2:S≤q/2) (hμ:0≤μ) (hμ2:μ≤2) (hx:0≤x) (hy:0≤y)
    (hxy:x^2+y^2≤2*S*(μ+p^(-(1/6:ℝ)))) :
    (x+Real.sqrt q*p^(-(1/4:ℝ)))^2+(y+Real.sqrt q*p^(-(1/4:ℝ)))^2≤2*S*(μ+21*p^(-(1/6:ℝ))) := by
  have hp0:0<p:=by linarith
  have hq0:0≤q:=by linarith
  have hδ:p^(-(1/6:ℝ))≤1:=by rw [←Real.rpow_zero p]; exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have hsum:x^2+y^2≤3*q:=by
    calc
      _≤2*S*(μ+p^(-(1/6:ℝ))):=hxy
      _≤2*(q/2)*(2+1):=by gcongr
      _=_:=by ring
  have hbound:x≤2*Real.sqrt q ∧ y≤2*Real.sqrt q:=by
    constructor <;> apply le_of_sq_le_sq _ (by positivity) <;> rw [mul_pow,Real.sq_sqrt hq0] <;> nlinarith [sq_nonneg x,sq_nonneg y]
  let R:=Real.sqrt q*p^(-(1/4:ℝ))
  have hRp:R^2=q*p^(-(1/2:ℝ)):=by
    unfold R
    rw [mul_pow,Real.sq_sqrt hq0,←Real.rpow_natCast,←Real.rpow_mul hp0.le]
    norm_num
  have hr:p^(-(1/2:ℝ))≤p^(-(1/4:ℝ)):=Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have hc:2*x*R+2*y*R+2*R^2≤10*q*p^(-(1/4:ℝ)):=by
    have h:=mul_le_mul_of_nonneg_right (add_le_add hbound.1 hbound.2) (show 0≤R by unfold R; positivity)
    have he:Real.sqrt q*R=q*p^(-(1/4:ℝ)):=by unfold R; rw [←mul_assoc,←pow_two,Real.sq_sqrt hq0]
    nlinarith only [h,he,hRp,mul_le_mul_of_nonneg_left hr hq0]
  have hs:10*q*p^(-(1/4:ℝ))≤2*S*(20*p^(-(1/6:ℝ))):=by
    calc
      _≤10*q*p^(-(1/6:ℝ)):=by exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by norm_num)) (by positivity)
      _=2*(q/4)*(20*p^(-(1/6:ℝ))):=by ring
      _≤_:=by gcongr
  change (x+R)^2+(y+R)^2≤_
  nlinarith only [hc,hs,hxy]

theorem v3Even_perp_norm_numeric {p q j B F T:ℝ} (hp:1≤p) (hq:1≤q) (_hj:0<j)
    (hB:q/4≤B) (hF:0<F) (_hT:0≤T) (hFT:B*T^2<j*F^2) :
    (2*T*v3BaseError p q/F)^2≤16*j*p^(-(1/3:ℝ)) := by
  have h1:q*T^2≤4*j*F^2:=by nlinarith only [mul_le_mul_of_nonneg_right hB (sq_nonneg T),hFT]
  rw [div_pow,mul_pow,mul_pow,v3BaseError_sq (by linarith : 0<p) (by linarith : 0≤q)]
  apply (div_le_iff₀ (sq_pos_of_pos hF)).mpr
  have hh:=mul_le_mul_of_nonneg_right h1 (show 0≤p^(-(1/3:ℝ)) by positivity)
  nlinarith only [hh]
end YangEvenCuts
