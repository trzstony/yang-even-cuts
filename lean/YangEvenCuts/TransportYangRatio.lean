import YangEvenCuts.TransportOneStepActual
namespace YangEvenCuts
theorem transport_yang_shift_sq (r s t:ℕ):
    ((r:ℝ)+1)*((s:ℝ)+t+1)*yang (r+1) s t=
      ((t:ℝ)+1)*((r:ℝ)+s+1)*yang r s (t+1):=by
  unfold yang
  simp only [show r+1+s=(r+s)+1 by omega,show t+(r+1)=(t+r)+1 by omega,
    show s+(t+1)=(s+t)+1 by omega,show t+1+r=(t+r)+1 by omega,
    show 1+r+s+t=r+s+t+1 by omega,show r+s+(t+1)=r+s+t+1 by omega,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  <;> ring
  rw [show 1+r+s+t=(r+s+t)+1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_add]
  ring

theorem transport_yang_shift_root (r s t:ℕ):
    Real.sqrt (((r:ℝ)+1)*((s:ℝ)+t+1))*Real.sqrt (yang (r+1) s t)=
      Real.sqrt (((t:ℝ)+1)*((r:ℝ)+s+1))*Real.sqrt (yang r s (t+1)):=by
  rw [←Real.sqrt_mul (by positivity),←Real.sqrt_mul (by positivity),transport_yang_shift_sq]

theorem transport_scale_factor {n b m:ℕ} (hb:0<b) (hbn:b<n) (hm:m<n)
    (l:ℤ) (hl:(m:ℤ)=b+l):
    Real.sqrt (particleR n b)*transportLayerFactor n b l=
      Real.sqrt (((m:ℝ)+1)*((n:ℝ)-m)/(n:ℝ)):=by
  have hn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hb0:0<(b:ℝ):=by exact_mod_cast hb
  have hbn':(b:ℝ)<n:=by exact_mod_cast hbn
  have hm':(m:ℝ)<n:=by exact_mod_cast hm
  have hl':(m:ℝ)=b+l:=by exact_mod_cast hl
  unfold transportLayerFactor transportLayerFactorSq
  rw [←Real.sqrt_mul (transport_particleR_min hb hbn).1.le]
  congr 1
  rw [←hl', show (n:ℝ)-b-l=(n:ℝ)-m by linarith]
  unfold particleR
  field_simp
  <;> ring

theorem transport_yang_scale_match {n b c r s t:ℕ} (hn:n=r+s+t+1) (hb:0<b) (hbn:b<n)
    (hc:0<c) (hcn:c<n) (l h:ℤ) (hl:(r:ℤ)=b+l) (hh:(t:ℤ)=c+h):
    (Real.sqrt (particleR n b)*transportLayerFactor n b l)*Real.sqrt (yang (r+1) s t)=
    (Real.sqrt (particleR n c)*transportLayerFactor n c h)*Real.sqrt (yang r s (t+1)):=by
  rw [transport_scale_factor hb hbn (show r<n by omega) l hl,transport_scale_factor hc hcn (show t<n by omega) h hh]
  rw [Real.sqrt_div (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (show r≤n by omega)))),
    Real.sqrt_div (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (show t≤n by omega))))]
  have hn':(n:ℝ)=(r:ℝ)+s+t+1:=by exact_mod_cast hn
  rw [show (n:ℝ)-r=(s:ℝ)+t+1 by linarith,show (n:ℝ)-t=(r:ℝ)+s+1 by linarith]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,transport_yang_shift_root]
end YangEvenCuts
