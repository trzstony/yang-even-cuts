import YangEvenCuts.TransportOneStepNumeric
import YangEvenCuts.PairCentralNumeric
namespace YangEvenCuts

theorem transport_K_upper {r:ℕ} (hr:1≤r):
    transportK r≤40*(r:ℝ)^(1/8:ℝ) := by
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hr1:1≤(r:ℝ):=by exact_mod_cast hr
  have hlog:=Real.log_le_rpow_div hr0.le (show 0<(1/4:ℝ) by norm_num)
  have hh:Real.log r≤4*(r:ℝ)^(1/4:ℝ):=by linarith
  have hs:=Real.sqrt_le_sqrt hh
  rw [Real.sqrt_mul (by norm_num:0≤(4:ℝ)),show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)],
    show Real.sqrt ((r:ℝ)^(1/4:ℝ))=(r:ℝ)^(1/8:ℝ) by rw [Real.sqrt_eq_rpow,←Real.rpow_mul hr0.le]; norm_num] at hs
  norm_num at hs
  unfold transportK
  linarith

theorem transport_window_delta {r:ℕ} (hr:1≤r) (R:ℝ) (hR:(2:ℝ)*r/3≤R):
    let W:=12*transportK r*Real.sqrt R
    2*(W+1)/R≤2000*(r:ℝ)^(-(3/8:ℝ)) := by
  dsimp only
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hr1:1≤(r:ℝ):=by exact_mod_cast hr
  have hR0:0<R:=by linarith
  have hRs:0<Real.sqrt R:=Real.sqrt_pos.mpr hR0
  have hK:=transport_K_upper hr
  have hinv: R⁻¹≤(3/2:ℝ)*(r:ℝ)⁻¹:=by
    calc
      _≤(2*(r:ℝ)/3)⁻¹:=inv_anti₀ (by positivity) hR
      _=_:=by ring
  have hS:Real.sqrt (r:ℝ)≤2*Real.sqrt R:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hr0.le,Real.sq_sqrt hR0.le]
    nlinarith
  have hsdiv:(Real.sqrt R)⁻¹≤2*(Real.sqrt (r:ℝ))⁻¹:=by
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (Real.sqrt_pos.2 hr0)).mpr
    have hh:=mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hRs.le)
    rw [mul_left_comm,inv_mul_cancel₀ hRs.ne',mul_one] at hh
    exact hh
  have hp: (r:ℝ)^(-(1:ℝ))≤(r:ℝ)^(-(3/8:ℝ)):=Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  rw [Real.rpow_neg_one] at hp
  have hpart:24*transportK r*(Real.sqrt R)⁻¹≤1920*(r:ℝ)^(-(3/8:ℝ)):=by
    have ht:=mul_le_mul (mul_le_mul_of_nonneg_left hK (show 0≤(24:ℝ) by norm_num)) hsdiv
      (inv_nonneg.mpr hRs.le) (by positivity)
    rw [show (Real.sqrt (r:ℝ))⁻¹=(r:ℝ)^(-(1/2:ℝ)) by rw [Real.sqrt_eq_rpow,Real.rpow_neg hr0.le]] at ht
    calc
      _≤_:=ht
      _= _:=by rw [show 24*(40*(r:ℝ)^(1/8:ℝ))*(2*(r:ℝ)^(-(1/2:ℝ)))=
        1920*((r:ℝ)^(1/8:ℝ)*(r:ℝ)^(-(1/2:ℝ))) by ring,←Real.rpow_add hr0]; norm_num
  have he:2*(12*transportK r*Real.sqrt R+1)/R=24*transportK r*(Real.sqrt R)⁻¹+2*R⁻¹:=by
    have hs2:Real.sqrt R*Real.sqrt R=R:=Real.mul_self_sqrt hR0.le
    field_simp
    nlinarith only [hs2,congrArg (fun a:ℝ=>24*transportK r*a) hs2,congrArg (fun a:ℝ=>2*a) (rfl:Real.sqrt R=Real.sqrt R)]
  rw [he]
  linarith only [hpart,hinv,hp,Real.rpow_nonneg hr0.le (-(3/8:ℝ))]
end YangEvenCuts
