import YangEvenCuts.SectorPureBound
namespace YangEvenCuts
set_option maxHeartbeats 750000

theorem sector_log_ratio (a:ℝ) (ha:0≤a) (ha1:a≤1/2):
    Real.log ((1+a)/(1-a))≤3*a:=by
  have hden:0<1-a:=by linarith
  have hnum:0<1+a:=by linarith
  rw [Real.log_div hnum.ne' hden.ne']
  have H1:=Real.log_le_sub_one_of_pos hnum
  have H2:=Real.log_le_sub_one_of_pos (inv_pos.mpr hden)
  rw [Real.log_inv] at H2
  have H3:(1-a)⁻¹-1≤2*a:=by
    apply sub_le_iff_le_add.mpr
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg ha (show 0≤1-2*a by linarith)]
  linarith

theorem sector_pure_scalar (j k l:ℕ) (hj:0<j) (hkl:l≤j+k):
    let a:ℝ:=(j:ℝ)/(2*((k:ℝ)+j))
    let b:ℝ:=(1-a)/2
    0<a ∧ 0<b ∧ a+b+b=1 ∧
      ((1-a)/a)^j*((1-b)/b)^k*((1-b)/b)^l≤
        (2*Real.exp 3*((k:ℝ)+j)/(j:ℝ))^j:=by
  dsimp only
  let a:ℝ:=(j:ℝ)/(2*((k:ℝ)+j))
  let b:ℝ:=(1-a)/2
  have hj0:0<(j:ℝ):=by exact_mod_cast hj
  have ha:0<a:=by unfold a; positivity
  have ha1:a≤1/2:=by unfold a; apply (div_le_iff₀ (by positivity)).mpr; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hb:0<b:=by unfold b; linarith
  have hs:a+b+b=1:=by unfold b; ring
  refine ⟨ha,hb,hs,?_⟩
  change ((1-a)/a)^j*((1-b)/b)^k*((1-b)/b)^l≤_
  have h1:(1-a)/a≤2*((k:ℝ)+j)/(j:ℝ):=by
    have H:(1-a)/a≤1/a:=div_le_div_of_nonneg_right (by linarith) ha.le
    refine H.trans_eq ?_
    unfold a
    field_simp
  have h2:(1-b)/b=(1+a)/(1-a):=by
    unfold b
    field_simp
    <;> ring
  have h3:(1+a)/(1-a)≤Real.exp (3*a):=by
    have hp:0<(1+a)/(1-a):=by positivity [show 0<1-a by linarith]
    rw [←Real.exp_log hp]
    exact Real.exp_le_exp.mpr (sector_log_ratio a ha.le ha1)
  have hkl':(l:ℝ)≤(j:ℝ)+k:=by exact_mod_cast hkl
  have H:(3*a)*((k:ℝ)+l)≤3*j:=by
    have H':a*(2*(k:ℝ)+j)≤(j:ℝ):=by
      unfold a
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0<2*((k:ℝ)+j) by positivity)).mpr
      nlinarith only [sq_nonneg (j:ℝ)]
    nlinarith only [H',mul_nonneg ha.le (show 0≤(j:ℝ)+k-l by linarith)]
  have hden:0<1-a:=by linarith
  have hA:0≤(1-a)/a:=div_nonneg hden.le ha.le
  have hB:0≤(1+a)/(1-a):=by positivity
  rw [h2,mul_assoc,←pow_add]
  calc
    _≤(2*((k:ℝ)+j)/(j:ℝ))^j*(Real.exp (3*a))^(k+l):=by gcongr
    _=(2*((k:ℝ)+j)/(j:ℝ))^j*Real.exp ((3*a)*((k:ℝ)+l)):=by rw [←Real.exp_nat_mul]; push_cast; ring_nf
    _≤(2*((k:ℝ)+j)/(j:ℝ))^j*Real.exp (3*j):=by gcongr
    _=_:=by rw [mul_comm (3:ℝ),Real.exp_nat_mul,←mul_pow]; ring_nf

end YangEvenCuts
