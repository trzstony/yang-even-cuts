import YangEvenCuts.TransportLayerNumeric
namespace YangEvenCuts

theorem transport_layer_conditions {n b:ℕ} (hb:0<b) (hbn:b<n)
    (W:ℝ) (hW:0≤W) (hsmall:4*(W+1)≤particleR n b) (l:ℤ) (hl:|(l:ℝ)|≤W):
    let R:=particleR n b
    let δ:=2*(W+1)/R
    ∃ m:ℕ,(m:ℤ)=b+l ∧ 1<m ∧ m≤n ∧ 0≤δ ∧ δ≤1/2 ∧
      pairKappa n m≤(1+δ)*R ∧ R/2≤(n:ℝ)-m+1 ∧ R/2≤(m:ℝ)-1 ∧
      |2*(b:ℝ)/n-2*(m:ℝ)/n|≤δ := by
  dsimp only
  let R:=particleR n b
  let δ:=2*(W+1)/R
  obtain ⟨hR,hRb,hRn,_⟩:=transport_particleR_min hb hbn
  change 0<R at hR
  change R≤(b:ℝ) at hRb
  change R≤(n:ℝ)-b at hRn
  change 4*(W+1)≤R at hsmall
  have hn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hb':(b:ℝ)<n:=by exact_mod_cast hbn
  have hRle:R≤n:=by linarith
  have hlow:1< (b:ℝ)+l := by linarith [(abs_le.mp hl).1]
  have hhigh:(b:ℝ)+l≤n:=by linarith [(abs_le.mp hl).2]
  have hpos:0≤(b:ℤ)+l:=by exact_mod_cast (show 0≤(b:ℝ)+l by linarith)
  let m:=((b:ℤ)+l).toNat
  have hm:(m:ℤ)=b+l:=Int.toNat_of_nonneg hpos
  have hmr:(m:ℝ)=(b:ℝ)+l:=by exact_mod_cast hm
  have hm1:1<m:=by exact_mod_cast (show (1:ℝ)<m by rw [hmr]; exact hlow)
  have hmn:m≤n:=by exact_mod_cast (show (m:ℝ)≤n by rw [hmr]; exact hhigh)
  have hδ:0≤δ:=by unfold δ; positivity
  have hδ':δ≤1/2:=by unfold δ; apply (div_le_iff₀ hR).mpr; linarith
  have hδR:δ*R=2*(W+1):=by unfold δ; field_simp
  have hκ:=transport_kappa_shift_upper (n:=n) (m:=m) (b:=b) (by omega) (by omega) hmn l hm
  have hκ':pairKappa n m ≤ (1+δ)*R:=by
    change _≤R+|(l:ℝ)|+1 at hκ
    nlinarith only [hκ,hl,hδR,hW]
  have ha:R/2≤(n:ℝ)-m+1:=by rw [hmr]; linarith [(abs_le.mp hl).2]
  have ha':R/2≤(m:ℝ)-1:=by rw [hmr]; linarith [(abs_le.mp hl).1]
  have hoff:|2*(b:ℝ)/n-2*(m:ℝ)/n|≤δ:=by
    rw [hmr,show 2*(b:ℝ)/n-2*((b:ℝ)+l)/n= -(2*(l:ℝ)/n) by ring,abs_neg,abs_div,abs_mul,abs_of_pos hn,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    apply (div_le_iff₀ hn).mpr
    have hD:=mul_le_mul_of_nonneg_left hRle hδ
    linarith
  exact ⟨m,hm,hm1,hmn,hδ,hδ',hκ',ha,ha',hoff⟩

end YangEvenCuts
