import YangEvenCuts.InverseFreshBand
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

theorem inverse_window_count (B z D Δ M a:ℝ) (hB:0<B) (hz:0<z) (hzB:z ≤ B)
    (hD:0<D) (hΔ:0<Δ) (hDΔ:D ≤ Δ) (hM:0<M) (ha:0<a) (ha2:a ≤ Real.log 2)
    (hzlo:Δ/(8*M) ≤ z) (hDlo:Δ/(16*(1+Real.log (2+B*M/Δ))) ≤ D):
    let L:=1+Real.log (2+B*M/Δ)
    ∃ m:ℕ,Even m ∧ 0 < m ∧ (m:ℝ)*a ≤ 23*L ∧
      ∃ S:Finset ℕ,S⊆Finset.range m ∧ 1/2 ≤ (S.card:ℝ)*a ∧
        ∀ j∈S,z*D/(1024*Δ) ≤ B*Real.exp (-(j:ℝ)*a) ∧
          B*Real.exp (-(j:ℝ)*a) ≤ z*D/(256*Δ):=by
  let X:=B*M/Δ
  let L:=1+Real.log (2+X)
  let W:=256*B*Δ/(z*D)
  let A:=Real.log W
  have hX:0 < X:=by positivity
  have hL:1 ≤ L:=by
    have H:=Real.log_nonneg (show 1 ≤ 2+X by linarith)
    dsimp [L]; linarith
  have hL0:0 < L:=by linarith
  have hW:0 < W:=by positivity
  have hW1:1 ≤ W:=by
    apply (le_div_iff₀ (by positivity : 0<z*D)).2
    have hh:=mul_le_mul hzB hDΔ hD.le hB.le
    nlinarith [mul_pos hB hΔ]
  have hA:0 ≤ A:=Real.log_nonneg hW1
  have hz':Δ ≤ z*(8*M):=(div_le_iff₀ (by positivity)).1 hzlo
  have hD':Δ ≤ D*(16*L):=(div_le_iff₀ (by positivity)).1 hDlo
  have hWupper:W ≤ 32768*X*L:=by
    unfold W
    apply (div_le_iff₀ (by positivity : 0<z*D)).2
    dsimp [X]
    have hh:=mul_le_mul hz' hD' hΔ.le (by positivity : 0 ≤ z*(8*M))
    have hprod:Δ^2 ≤ 128*z*D*M*L:=by nlinarith only [hh]
    rw [show 32768*(B*M/Δ)*L*(z*D)=(256*B*(128*z*D*M*L))/Δ by field_simp; ring]
    apply (le_div_iff₀ hΔ).2
    nlinarith only [mul_le_mul_of_nonneg_left hprod (show 0 ≤ 256*B by positivity)]
  have hlog2:1/2 ≤ Real.log 2:=by
    have H:=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at H
    linarith
  have hlog2upper:Real.log 2 ≤ 1:=by
    have H:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at H
    exact H
  have hlog4:Real.log 4=2*Real.log 2:=by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have hAupper:A ≤ 17*L:=by
    have H:=Real.log_le_log hW hWupper
    rw [Real.log_mul (by positivity) hL0.ne',Real.log_mul (by norm_num) hX.ne',
      show Real.log 32768=15*Real.log 2 by rw [show (32768:ℝ)=2^15 by norm_num,Real.log_pow]; norm_num] at H
    have hlogX:=Real.log_le_log hX (show X ≤ 2+X by linarith)
    have hlogL:=Real.log_le_sub_one_of_pos hL0
    change Real.log W ≤ 17*L
    dsimp only [L] at H hlogX hlogL hL ⊢
    linarith
  obtain ⟨m,hm,hmp,hmup,S,hS,hcard,hj⟩:=inverse_fresh_band_indices A a (Real.log 4) hA ha (by rw [hlog4]; linarith)
  refine ⟨m,hm,hmp,?_,S,hS,?_,?_⟩
  · rw [hlog4] at hmup
    linarith
  · rw [hlog4] at hcard
    linarith
  · intro j hjS
    obtain ⟨hjl,hju⟩:=hj j hjS
    have hlow:Real.exp (-(A+Real.log 4)) ≤ Real.exp (-(j:ℝ)*a):=Real.exp_le_exp.mpr (by linarith)
    have hupp:Real.exp (-(j:ℝ)*a) ≤ Real.exp (-A):=Real.exp_le_exp.mpr (by linarith)
    have hex:Real.exp (-A)=1/W:=by change Real.exp (-Real.log W)=1/W; rw [Real.exp_neg,Real.exp_log hW,one_div]
    rw [show -(A+Real.log 4)= -A+(-Real.log 4) by ring,Real.exp_add,hex,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<4)] at hlow
    rw [hex] at hupp
    have h1:B*(1/W*(4:ℝ)⁻¹)=z*D/(1024*Δ):=by dsimp [W]; field_simp; ring
    have h2:B*(1/W)=z*D/(256*Δ):=by dsimp [W]; field_simp
    exact ⟨h1 ▸ mul_le_mul_of_nonneg_left hlow hB.le,h2 ▸ mul_le_mul_of_nonneg_left hupp hB.le⟩

end YangEvenCuts
