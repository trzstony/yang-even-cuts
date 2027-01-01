import YangEvenCuts.TransportLayerConditions
namespace YangEvenCuts
section
variable {n b:ℕ}
local notation "R" => particleR n b
local notation "σ" => (1-2*(b:ℝ)/n)

theorem transport_factor_bounds (hb:0<b) (hbn:b<n)
    (W:ℝ) (hW:0≤W) (hsmall:4*(W+1)≤R)
    (l:ℤ) (hl:|(l:ℝ)|≤W):
    |1-transportLayerFactorSq n b l|≤2*(W+1)/R ∧
    |1-transportLayerFactorSq n b l+σ*((l:ℝ)+1)/R|≤(1+(W^2+W)/n)/R ∧
    1/2≤transportLayerFactorSq n b l := by
  obtain ⟨hR,hRb,hRn,_⟩:=transport_particleR_min hb hbn
  have hn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hb0:0≤(b:ℝ):=by positivity
  have hb1:(b:ℝ)≤n:=by exact_mod_cast hbn.le
  have hRle:R≤n:=by linarith
  have hfrac:0≤(b:ℝ)/n ∧ (b:ℝ)/n≤1:=⟨by positivity,(div_le_one hn).mpr hb1⟩
  have hσ:|σ|≤1:=by
    rw [show 2*(b:ℝ)/n=2*((b:ℝ)/n) by ring]
    exact abs_le.mpr ⟨by linarith only [hfrac.2],by linarith only [hfrac.1]⟩
  have hσl:|σ*(l:ℝ)|≤W:=by
    rw [abs_mul]
    exact (mul_le_mul hσ hl (abs_nonneg _) (by norm_num)).trans_eq (one_mul W)
  have hsmallW:W+1≤n:=by linarith
  have hquad:|((l:ℝ)^2+l)/n|≤(W^2+W)/n:=by
    rw [abs_div,abs_of_pos hn]
    apply div_le_div_of_nonneg_right _ hn.le
    have hh:=abs_add_le ((l:ℝ)^2) (l:ℝ)
    rw [abs_of_nonneg (sq_nonneg (l:ℝ))] at hh
    have h2:=pow_le_pow_left₀ (abs_nonneg (l:ℝ)) hl 2
    rw [sq_abs] at h2
    linarith only [hh,h2,hl]
  have hquad':(W^2+W)/n≤W:=by
    apply (div_le_iff₀ hn).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hsmallW hW]
  have he:=transport_factor_identity hb hbn l
  have hfirst:|1-transportLayerFactorSq n b l|≤2*(W+1)/R:=by
    rw [he,show 1-(1+(σ*(l:ℝ)+1-(b:ℝ)/n)/R-((l:ℝ)^2+l)/(n*R))=
      (-(σ*(l:ℝ))-(1-(b:ℝ)/n)+((l:ℝ)^2+l)/n)/R by field_simp <;> ring,
      abs_div,abs_of_pos hR]
    apply div_le_div_of_nonneg_right _ hR.le
    have ht:=abs_add_le (-(σ*(l:ℝ))-(1-(b:ℝ)/n)) (((l:ℝ)^2+l)/n)
    have h₂:=abs_add_le (-(σ*(l:ℝ))) (-(1-(b:ℝ)/n))
    rw [abs_neg,abs_neg,abs_of_nonneg (by linarith [hfrac.2]:0≤1-(b:ℝ)/n)] at h₂
    change |-(σ*(l:ℝ))-(1-(b:ℝ)/n)|≤|σ*(l:ℝ)|+(1-(b:ℝ)/n) at h₂
    linarith only [ht,h₂,hσl,hquad.trans hquad',hfrac.1]
  have hsecond:|1-transportLayerFactorSq n b l+σ*((l:ℝ)+1)/R|≤(1+(W^2+W)/n)/R:=by
    rw [he,show 1-(1+(σ*(l:ℝ)+1-(b:ℝ)/n)/R-((l:ℝ)^2+l)/(n*R))+σ*((l:ℝ)+1)/R=
      (-(b:ℝ)/n+((l:ℝ)^2+l)/n)/R by field_simp <;> ring,abs_div,abs_of_pos hR]
    apply div_le_div_of_nonneg_right _ hR.le
    have hh:=abs_add_le (-(b:ℝ)/n) (((l:ℝ)^2+l)/n)
    rw [show -(b:ℝ)/n= -((b:ℝ)/n) by ring,abs_neg,abs_of_nonneg hfrac.1] at hh
    rw [show -(b:ℝ)/n= -((b:ℝ)/n) by ring]
    linarith only [hh,hfrac.2,hquad]
  have hhalf:2*(W+1)/R≤1/2:=(div_le_iff₀ hR).mpr (by linarith)
  exact ⟨hfirst,hsecond,by linarith only [(abs_le.mp hfirst).2,hhalf]⟩
end
end YangEvenCuts
