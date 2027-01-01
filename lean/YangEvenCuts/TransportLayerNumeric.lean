import YangEvenCuts.PairAffineFrame
import YangEvenCuts.TransferConstant
namespace YangEvenCuts

noncomputable def transportK (r:ℕ):ℝ:=20*Real.sqrt (Real.log r)
noncomputable def transportLayerFactorSq (n b:ℕ) (l:ℤ):ℝ:=
  (((b:ℝ)+l+1)*((n:ℝ)-b-l))/((b:ℝ)*((n:ℝ)-b))

theorem transport_particleR_min {n b:ℕ} (hb:0<b) (hbn:b<n) :
    let R:=particleR n b
    0<R ∧ R≤(b:ℝ) ∧ R≤(n:ℝ)-b ∧
      ((b:ℝ)≤2*R ∨ (n:ℝ)-b≤2*R) := by
  dsimp only
  have hn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hb':0<(b:ℝ):=by exact_mod_cast hb
  have hbn':(b:ℝ)<n:=by exact_mod_cast hbn
  have he:particleR n b=(b:ℝ)*((n:ℝ)-b)/n:=by unfold particleR; field_simp
  rw [he]
  refine ⟨by positivity,?_,?_,?_⟩
  · apply (div_le_iff₀ hn).mpr
    nlinarith
  · apply (div_le_iff₀ hn).mpr
    nlinarith [sq_nonneg ((n:ℝ)-b)]
  · by_cases h:2*(b:ℝ)≤n
    · left
      rw [←mul_div_assoc]
      apply (le_div_iff₀ hn).mpr
      nlinarith [mul_nonneg hb'.le (show 0≤(n:ℝ)-2*b by linarith)]
    · right
      rw [←mul_div_assoc]
      apply (le_div_iff₀ hn).mpr
      nlinarith [mul_nonneg (show 0≤(n:ℝ)-b by linarith) (show 0≤2*(b:ℝ)-n by linarith)]

theorem transport_kappa_shift_upper {n b m:ℕ} (hn:0<n) (hb:b≤n) (hm:m≤n) (l:ℤ)
    (hl:(m:ℤ)=b+l) :
    pairKappa n m≤particleR n b+|(l:ℝ)|+1 := by
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  have hbr:(b:ℝ)≤n:=by exact_mod_cast hb
  have hmr:(m:ℝ)≤n:=by exact_mod_cast hm
  have hl':(m:ℝ)=b+l:=by exact_mod_cast hl
  have hσ:|1-2*(b:ℝ)/n|≤1:=by
    apply abs_le.mpr
    constructor <;> (field_simp; nlinarith)
  have he:pairKappa n m=particleR n b+(1-2*(b:ℝ)/n)*(l:ℝ)+(m:ℝ)/n-(l:ℝ)^2/n:=by
    unfold pairKappa particleR
    rw [hl']
    field_simp <;> ring
  have ht:(1-2*(b:ℝ)/n)*(l:ℝ)≤|(l:ℝ)|:=by
    calc
      _ ≤ |(1-2*(b:ℝ)/n)*(l:ℝ)|:=le_abs_self _
      _ = _*|(l:ℝ)|:=abs_mul _ _
      _ ≤ _:=by simpa using mul_le_mul_of_nonneg_right hσ (abs_nonneg (l:ℝ))
  rw [he]
  have hh:(m:ℝ)/n≤1:=(div_le_one hn').mpr hmr
  linarith [div_nonneg (sq_nonneg (l:ℝ)) hn'.le]

theorem transport_factor_identity {n b:ℕ} (hb:0<b) (hbn:b<n) (l:ℤ) :
    transportLayerFactorSq n b l=
      1+((1-2*(b:ℝ)/n)*l+1-(b:ℝ)/n)/particleR n b-((l:ℝ)^2+l)/(n*particleR n b) := by
  have hn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hb':0<(b:ℝ):=by exact_mod_cast hb
  have hd:0<(n:ℝ)-b:=by
    have h:(b:ℝ)<n:=by exact_mod_cast hbn
    linarith
  have hR:particleR n b=(b:ℝ)*((n:ℝ)-b)/n:=by unfold particleR; field_simp
  unfold transportLayerFactorSq
  rw [hR]
  field_simp <;> ring
end YangEvenCuts
