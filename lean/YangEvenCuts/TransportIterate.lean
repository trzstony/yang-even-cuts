import YangEvenCuts.TransportHeatScale
namespace YangEvenCuts
set_option maxHeartbeats 300000

theorem transport_iterate_bound (f:ℕ→ℝ) (L:ℕ) (a:ℝ) (ha:0≤a) (ha1:a≤1/2)
    (h:∀ j<L,f j≤1+a*f (j+1)):
    f 0≤1+2*a+a^L*f L:=by
  have haux (k:ℕ) (hk:k≤L):f (L-k)≤1+2*a+a^k*f L:=by
    induction k with
    | zero =>
      simp only [Nat.sub_zero,pow_zero,one_mul]
      linarith
    | succ k ih =>
      have hkl:k<L:=by omega
      have hj:L-(k+1)<L:=by omega
      have hstep:=h (L-(k+1)) hj
      rw [show L-(k+1)+1=L-k by omega] at hstep
      have hh:=mul_le_mul_of_nonneg_left (ih (by omega)) ha
      have hsmall:a*(1+2*a)≤2*a:=by nlinarith [mul_nonneg ha (show 0≤1-2*a by linarith)]
      rw [pow_succ]
      nlinarith only [hstep,hh,hsmall]
  simpa only [Nat.sub_self] using haux L le_rfl

theorem transport_terminal_rate (r:ℝ) (hr:1≤r) (C B:ℝ) (hC:0≤C) (hB:0≤B):
    (C*r^(-(1/4000:ℝ)))^1100*(B*r^(1/4:ℝ))≤C^1100*B*r^(-(1/4000:ℝ)):=by
  have hr0:0<r:=by linarith
  rw [mul_pow,←Real.rpow_mul_natCast hr0.le]
  calc
    _=C^1100*B*r^(-(1/40:ℝ)):=by
      rw [show C^1100*r^(-(1/4000:ℝ)*(1100:ℕ))*(B*r^(1/4:ℝ))=
        C^1100*B*(r^(-(1/4000:ℝ)*(1100:ℕ))*r^(1/4:ℝ)) by ring,←Real.rpow_add hr0]
      norm_num
    _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by norm_num)) (by positivity)
end YangEvenCuts
