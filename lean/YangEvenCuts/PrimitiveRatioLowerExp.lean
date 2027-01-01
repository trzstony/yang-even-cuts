import YangEvenCuts.PrimitiveNormalized

namespace YangEvenCuts
open scoped BigOperators

theorem primitiveRatio_lower_exp (d q i j:ℕ) (hq:0<q) (hd:2*q≤d) (hij:i≤j) (hjq:j≤q) (h2j:2*j≤q) :
    particleFraction d q^(j-i)*Real.exp (-2*(j:ℝ)^2/(q:ℝ))≤primitiveRatio d q i j := by
  have hqp:0<(q:ℝ):=by exact_mod_cast hq
  have hdp:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  let a:ℝ:=(j:ℝ)/q
  have ha:0≤a:=by dsimp [a]; positivity
  have ha1:a≤1/2:=by
    unfold a
    apply (div_le_iff₀ hqp).mpr
    have h:(2:ℝ)*(j:ℝ)≤q:=by exact_mod_cast h2j
    linarith
  have hlog:-2*a≤Real.log (1-a):=by
    have hp:0<1-a:=by linarith
    have h:=Real.one_sub_inv_le_log_of_pos hp
    have he:-2*a≤1-(1-a)⁻¹:=by
      have hh:(1-a)⁻¹≤1+2*a:=by
        rw [inv_eq_one_div,div_le_iff₀ hp]
        nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
      linarith
    exact he.trans h
  have hpow:Real.exp (-2*(j:ℝ)^2/(q:ℝ))≤(1-a)^(j-i):=by
    rw [← Real.exp_log (pow_pos (by linarith:0<1-a) _),Real.log_pow]
    apply Real.exp_le_exp.mpr
    have h:=mul_le_mul_of_nonneg_left hlog (show 0≤((j-i:ℕ):ℝ) by positivity)
    have hjk:((j-i:ℕ):ℝ)≤(j:ℝ):=by exact_mod_cast Nat.sub_le j i
    have he: -2*(j:ℝ)^2/(q:ℝ)=(j:ℝ)*(-2*a):=by unfold a; ring
    rw [he]
    exact (mul_le_mul_of_nonpos_right hjk (by linarith: -2*a≤0)).trans h
  have hb:=particleFraction_pos d q hq hd
  apply (mul_le_mul_of_nonneg_left hpow (pow_nonneg hb.le _)).trans
  rw [← mul_pow,show particleFraction d q*(1-a)=((q:ℝ)-(j:ℝ))/(d:ℝ) by unfold particleFraction a; field_simp]
  exact primitiveRatio_lower_product d q i j hq hd hij hjq h2j

end YangEvenCuts
