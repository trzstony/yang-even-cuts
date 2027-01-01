import YangEvenCuts.SectorPairedScalar
namespace YangEvenCuts
set_option maxHeartbeats 500000

theorem sector_yang_shift (r s t:ℕ):
    yang r s (t+1)/yang (r+1) s t =
      (((r:ℝ)+1)*((s:ℝ)+t+1))/(((r:ℝ)+s+1)*((t:ℝ)+1)):=by
  unfold yang
  rw [show s+(t+1)=s+t+1 by omega,show (t+1)+r=t+r+1 by omega,
      show r+s+(t+1)=r+s+t+1 by omega,show r+1+s=r+s+1 by omega,
      show t+(r+1)=t+r+1 by omega,show r+s+1+t=r+s+t+1 by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  <;> ring

theorem sector_yang_shift_bound (r s t:ℕ) (hs:0<s) (hst:s≤t):
    yang r s (t+1)/yang (r+1) s t≤3*((r:ℝ)+1)/(s:ℝ):=by
  rw [sector_yang_shift]
  have hs0:0<(s:ℝ):=by exact_mod_cast hs
  have hst0:(s:ℝ)≤t:=by exact_mod_cast hst
  apply (div_le_iff₀ (by positivity)).mpr
  have he:3*((r:ℝ)+1)/(s:ℝ)*(((r:ℝ)+s+1)*((t:ℝ)+1)) =
      3*((r:ℝ)+1)*(((r:ℝ)+s+1)/(s:ℝ))*((t:ℝ)+1):=by ring
  rw [he]
  have h1:1≤((r:ℝ)+s+1)/(s:ℝ):=(le_div_iff₀ hs0).mpr (by linarith)
  have h2:((s:ℝ)+t+1)≤3*((t:ℝ)+1):=by linarith
  have h3:=mul_le_mul_of_nonneg_left h2 (show 0≤(r:ℝ)+1 by positivity)
  have h4:=mul_le_mul_of_nonneg_right h1 (show 0≤3*((r:ℝ)+1)*((t:ℝ)+1) by positivity)
  nlinarith only [h3,h4]

end YangEvenCuts
