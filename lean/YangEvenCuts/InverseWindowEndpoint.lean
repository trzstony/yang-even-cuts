import YangEvenCuts.InverseOrbitDeficit
import YangEvenCuts.InverseHistoryAngle
import YangEvenCuts.InverseFreshProduct
import YangEvenCuts.InverseWindowCount
import YangEvenCuts.MajoranaSmallAngleEndpoint
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

theorem inverse_window_constant (Δ D L a m k:ℝ) (hΔ:0 < Δ) (hD:0 < D) (hL:1 ≤ L) (ha:0<a)
    (hm:0 < m) (hk:1/2 ≤ k*a) (hma:m*a ≤ 23*L) (hDlo:Δ/(16*L) ≤ D):
    Δ/(2^32*L^3) ≤ (D^2/(16384*Δ))*k/(8*m):=by
  have hL0:0 < L:=by linarith
  have hk0:0<k:=pos_of_mul_pos_left (by linarith) ha.le
  have hkm:m ≤ 46*k*L:=by
    apply le_of_mul_le_mul_right _ ha
    have H:=mul_le_mul_of_nonneg_right hk hL0.le
    nlinarith only [H,hma]
  have hratio:1/(46*L) ≤ k/m:=by
    apply (div_le_div_iff₀ (by positivity) hm).2
    linarith only [hkm]
  have hD2:(Δ/(16*L))^2 ≤ D^2:=pow_le_pow_left₀ (by positivity) hDlo 2
  have hδ:Δ/(4194304*L^2) ≤ D^2/(16384*Δ):=by
    have he:((Δ/(16*L))^2)/(16384*Δ)=Δ/(4194304*L^2):=by field_simp; ring
    rw [←he]
    exact div_le_div_of_nonneg_right hD2 (by positivity)
  calc
    _ ≤ (Δ/(4194304*L^2))*(1/(46*L))/8:=by
      field_simp
      nlinarith only [hΔ]
    _ ≤ (D^2/(16384*Δ))*(k/m)/8:=by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul hδ hratio (by positivity) (by positivity)
    _=_:=by ring

theorem inverse_angle_estimate {n:ℕ} (f:PlaneFock n) (hn:‖f‖=1) (hf:InverseFixedParity 0 f) (hd:0<n)
    (B:ℝ) (hB:0<B) (hB1:B ≤ 1/2) (hΔ:0<1-inverseP f B):
    let Δ:=1-inverseP f B
    let M:=inverseDegreeMean f
    let L:=1+Real.log (2+B*M/Δ)
    Δ/(2^32*L^3) ≤ 1-majoranaRotationReturn f (Real.arcsin (Real.sqrt B)):=by
  let Δ:=1-inverseP f B
  let M:=inverseDegreeMean f
  let L:=1+Real.log (2+B*M/Δ)
  let θ:=Real.arcsin (Real.sqrt B)
  change Δ/(2^32*L^3) ≤ 1-majoranaRotationReturn f θ
  have hΔ0:0 < Δ:=hΔ
  have hPbase:=inverseP_bounds f hn B hB.le
  have hΔ1:Δ ≤ 1:=by dsimp [Δ]; linarith [hPbase.1]
  have hΔM:Δ ≤ B*M:=hPbase.2.2
  have hM:0 < M:=by by_contra! H; linarith [mul_nonpos_of_nonneg_of_nonpos hB.le H]
  have hL:1 ≤ L:=by
    have he:0 ≤ B*M/Δ:=by positivity
    have H:=Real.log_nonneg (show 1 ≤ 2+B*M/Δ by linarith)
    dsimp [L]; linarith
  have hL0:0 < L:=by linarith
  have hθ:=smallAngle_start_theta B hB hB1
  change 0 < θ ∧ θ ≤ Real.pi/4 ∧ Real.sin θ^2=B at hθ
  let U:=majoranaRotationReturn f θ
  change Δ/(2^32*L^3) ≤ 1-U
  by_cases hU:U<1/2
  · have hh:Δ/(2^32*L^3) ≤ 1/2:=by
      apply (div_le_iff₀ (by positivity)).2
      have he:1 ≤ L^3:=one_le_pow₀ hL
      nlinarith only [hΔ1,he]
    linarith
  have hUhalf:1/2 ≤ U:=le_of_not_gt hU
  have hU0:0 < U:=by linarith
  have hU1:U ≤ 1:=majoranaRotationReturn_le_one f hn θ
  have hfe:IsEvenFock f:=by
    intro S hS
    apply hf
    simp only [Nat.zero_mod]
    intro he
    apply hS
    exact Nat.even_iff.mpr he
  obtain ⟨z,hz,hzB,hzlo,hP,hDlo⟩:=inverse_dyadic_choice f hn B hB hΔ
  let D:=inverseP f z-inverseP f (2*z)
  have hDlo':Δ/(16*L) ≤ D:=hDlo
  have hD:0 < D:=(by positivity : 0 < Δ/(16*L)).trans_le hDlo'
  obtain ⟨x,hx,hmax⟩:=inverseP_attained f z
  have hDΔ:D ≤ Δ:=(inverseP_drop_at_max f x z B hz.le hzB hn hx hmax).2
  let a:=smallAngleDecay θ
  have ha:=smallAngleDecay_bounds θ hθ.1 hθ.2.1
  change 0<a ∧ a ≤ Real.log 2 at ha
  obtain ⟨m,hm,hmp,hma,S,hS,hcard,hj⟩:=inverse_window_count B z D Δ M a hB hz hzB hD hΔ0 hDΔ hM ha.1 ha.2 hzlo hDlo'
  let F:=fun j:ℕ=>majoranaRotationReturn f (smallAngleAt θ j)
  have hF:∀ j∈Finset.range m,0 ≤ F j ∧ F j ≤ 1:=by
    intro j hj
    have hr:=smallAngleAt_range θ hθ.1 hθ.2.1 j
    exact ⟨(majoranaRotationReturn_pos f hfe hn _ hr.1 hr.2).le,majoranaRotationReturn_le_one f hn _⟩
  have hδ:∀ j∈S,D^2/(16384*Δ) ≤ 1-F j:=by
    intro j hjS
    obtain ⟨hul,huu⟩:=hj j hjS
    let u:=B*Real.exp (-(j:ℝ)*a)
    change z*D/(1024*Δ) ≤ u at hul
    change u ≤ z*D/(256*Δ) at huu
    have hu:0 < u:=by positivity
    have hu1:u ≤ 1/2:=by
      have he:Real.exp (-(j:ℝ)*a) ≤ 1:=by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) ha.1.le)
      exact (mul_le_mul_of_nonneg_left he hB.le).trans (by simpa only [mul_one] using hB1)
    have hu_eq:u=Real.sin θ^2*Real.exp (-(j:ℝ)*smallAngleDecay θ):=by rw [hθ.2.2]
    let h:ℝ:=(2*u-u^2)/(1-u)^2
    obtain ⟨hh,hhl,hhu,hangle⟩:=inverse_history_angle_parameter θ hθ.1 hθ.2.1 j u hu_eq hu hu1
    change 0 < h at hh
    change u ≤ h at hhl
    change h ≤ 8*u at hhu
    change inverseAngle h=smallAngleAt θ j at hangle
    have hhi:h/z ≤ D/(32*Δ):=by
      apply (div_le_iff₀ hz).2
      have H:=mul_le_mul_of_nonneg_left huu (show 0 ≤ (8:ℝ) by norm_num)
      have he:8*(z*D/(256*Δ))=D/(32*Δ)*z:=by ring
      rw [he] at H
      linarith
    have hlo:D/(1024*Δ) ≤ h/z:=by
      apply (le_div_iff₀ hz).2
      have he:D/(1024*Δ)*z=z*D/(1024*Δ):=by ring
      rw [he]
      exact hul.trans hhl
    have hhz:h ≤ z:=by
      have H: D/(32*Δ) ≤ 1:=by apply (div_le_one (by positivity)).2; linarith
      exact (div_le_one hz).1 (hhi.trans H)
    have H:=inverseOrbit_good_band f hn hf hd B z h hz hzB hB1 hP hΔ hD hh hhz hlo hhi
    rw [hangle] at H
    exact H
  have hprod:U^(4*m) ≤ ∏ j∈Finset.range m,F j:=majorana_repeated_compression f hfe hn θ hθ.1 hθ.2.1 m hm
  have H:=inverse_fresh_product_deficit m hmp S hS U F (D^2/(16384*Δ)) hU0 hU1 hUhalf hF hδ hprod
  exact (inverse_window_constant Δ D L a (m:ℝ) (S.card:ℝ) hΔ0 hD hL ha.1 (by exact_mod_cast hmp) hcard hma hDlo').trans H

end YangEvenCuts
