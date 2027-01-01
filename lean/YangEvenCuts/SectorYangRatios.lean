import YangEvenCuts.SubsetTangentEventual
namespace YangEvenCuts
set_option maxHeartbeats 650000

theorem sector_yang_inc_third (r s t:ℕ):
    yang r s (t+1)/yang r s t =
      (((s:ℝ)+t+1)*((r:ℝ)+t+1))/(((t:ℝ)+1)*((r:ℝ)+s+t+1)):=by
  unfold yang
  rw [show s+(t+1)=s+t+1 by omega,show t+1+r=t+r+1 by omega,
      show r+s+(t+1)=r+s+t+1 by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  <;> ring

theorem sector_yang_dec_third (r s t:ℕ):
    yang r s t/yang r s (t+1) =
      (((t:ℝ)+1)*((r:ℝ)+s+t+1))/(((s:ℝ)+t+1)*((r:ℝ)+t+1)):=by
  have h:=sector_yang_inc_third r s t
  have hp:0<yang r s (t+1):=yang_pos _ _ _
  have hq:0<yang r s t:=yang_pos _ _ _
  calc
    _=(yang r s (t+1)/yang r s t)⁻¹:=by rw [inv_div]
    _=_:=by rw [h,inv_div]

theorem sector_yang_decrement_exact (r b c:ℕ):
    yang r b c/yang r (b+1) (c+1)=
      (((b:ℝ)+1)*((r:ℝ)+b+c+2))/(((r:ℝ)+b+1)*((b:ℝ)+c+2)) *
      ((((c:ℝ)+1)*((r:ℝ)+b+c+1))/(((r:ℝ)+c+1)*((b:ℝ)+c+1))):=by
  have H:yang r b (c+1)/yang r (b+1) (c+1)=
    (((b:ℝ)+1)*((r:ℝ)+b+c+2))/(((r:ℝ)+b+1)*((b:ℝ)+c+2)):=by
    rw [yang_swap₂₃ r b (c+1),yang_swap₂₃ r (b+1) (c+1),sector_yang_dec_third]
    push_cast
    ring
  have hf:yang r b (c+1)≠0:=(yang_pos _ _ _).ne'
  calc
    _=(yang r b (c+1)/yang r (b+1) (c+1))*(yang r b c/yang r b (c+1)):=by field_simp
    _=_:=by rw [H,sector_yang_dec_third]; ring

theorem sector_yang_decrement_bound (r b c:ℕ) (hbc:b≤c):
    yang r b c/yang r (b+1) (c+1)≤1-(r:ℝ)/(2*((r:ℝ)+b+1)):=by
  rw [sector_yang_decrement_exact]
  let X:=(((b:ℝ)+1)*((r:ℝ)+b+c+2))/(((r:ℝ)+b+1)*((b:ℝ)+c+2))
  let Z:=(((c:ℝ)+1)*((r:ℝ)+b+c+1))/(((r:ℝ)+c+1)*((b:ℝ)+c+1))
  have hX:0≤X:=by unfold X; positivity
  have hZ:Z≤1:=by
    unfold Z
    apply (div_le_one (by positivity)).mpr
    nlinarith [mul_nonneg (show 0≤(r:ℝ) by positivity) (show 0≤(b:ℝ) by positivity)]
  have hXX:X≤1-(r:ℝ)/(2*((r:ℝ)+b+1)):=by
    unfold X
    have hp:0<(r:ℝ)+b+1:=by positivity
    have hq:0<(b:ℝ)+c+2:=by positivity
    apply (div_le_iff₀ (mul_pos hp hq)).mpr
    have he:(1-(r:ℝ)/(2*((r:ℝ)+b+1)))*(((r:ℝ)+b+1)*((b:ℝ)+c+2))=
      (((r:ℝ)+b+1)-(r:ℝ)/2)*((b:ℝ)+c+2):=by field_simp <;> ring
    rw [he]
    have hb':(b:ℝ)≤c:=by exact_mod_cast hbc
    nlinarith [mul_nonneg (show 0≤(r:ℝ) by positivity) (sub_nonneg.mpr hb')]
  change X*Z≤_
  exact (mul_le_of_le_one_right hX hZ).trans hXX

theorem sector_paired_algebra_gap (r s n a b c d:ℝ) (hm:0<r+s):
    ((n-r)*a^2+r*b^2)*((n-s)*c^2+s*d^2)-
      (n*(n-r-s)*a^2*c^2+n/(r+s)*(s*a*d+r*b*c)^2)=
        r*s*((a*c-b*d)^2+(n-r-s)/(r+s)*(a*d-b*c)^2):=by
  field_simp
  <;> ring

end YangEvenCuts
