import YangEvenCuts.StringIntervalPrefix
namespace YangEvenCuts
set_option maxHeartbeats 600000

theorem stringInterval_mutual_loss (s p t Lm Lp:ℝ) (hs:4≤s) (hp:s/2≤p) (ht:s/2≤t)
    (hm:0≤Lm) (hf:0≤Lp)
    (h1:p/(p+1)*((t-1)/t)*Lm≤Lp)
    (h2:Lp≤p/(p-1)*((t+1)/t)*Lm):
    Lp≤(1+8/s)*Lm∧Lm≤(1+8/s)*Lp:=by
  have hs0:0<s:=by linarith
  have hp1:0<p-1:=by linarith
  have ht1:0<t-1:=by linarith
  have hp0:0<p:=by linarith
  have ht0:0<t:=by linarith
  have H1:p/(p-1)≤1+4/s:=by
    have H:1/(p-1)≤4/s:=(div_le_div_iff₀ hp1 hs0).mpr (by linarith)
    have HE:p/(p-1)=1+1/(p-1):=by field_simp <;> ring
    rw [HE]; linarith
  have H2:(t+1)/t≤1+2/s:=by
    have H:1/t≤2/s:=(div_le_div_iff₀ ht0 hs0).mpr (by linarith)
    have HE:(t+1)/t=1+1/t:=by field_simp <;> ring
    rw [HE]; linarith
  have H3:(1+4/s)*(1+2/s)≤1+8/s:=by
    apply le_of_mul_le_mul_right _ (show 0<s^2 by positivity)
    have HE:(1+4/s)*(1+2/s)*s^2=s^2+6*s+8:=by field_simp <;> ring
    have HF:(1+8/s)*s^2=s^2+8*s:=by field_simp <;> ring
    rw [HE,HF]; linarith
  have H4:p/(p-1)*((t+1)/t)≤1+8/s:=
    (mul_le_mul H1 H2 (by positivity) (by positivity)).trans H3
  have H5:t/(t-1)≤1+4/s:=by
    have H:1/(t-1)≤4/s:=(div_le_div_iff₀ ht1 hs0).mpr (by linarith)
    have HE:t/(t-1)=1+1/(t-1):=by field_simp <;> ring
    rw [HE]; linarith
  have H6:(p+1)/p≤1+2/s:=by
    have H:1/p≤2/s:=(div_le_div_iff₀ hp0 hs0).mpr (by linarith)
    have HE:(p+1)/p=1+1/p:=by field_simp <;> ring
    rw [HE]; linarith
  have H7:(p+1)/p*(t/(t-1))≤1+8/s:=
    (mul_le_mul H6 H5 (by positivity) (by positivity)).trans (by rw [mul_comm]; exact H3)
  have hi:0<(p+1)/p*(t/(t-1)):=by positivity
  have H8:=mul_le_mul_of_nonneg_left h1 hi.le
  have HE:(p+1)/p*(t/(t-1))*(p/(p+1)*((t-1)/t)*Lm)=Lm:=by field_simp <;> ring
  rw [HE] at H8
  exact ⟨h2.trans (mul_le_mul_of_nonneg_right H4 hm),H8.trans (mul_le_mul_of_nonneg_right H7 hf)⟩

end YangEvenCuts
