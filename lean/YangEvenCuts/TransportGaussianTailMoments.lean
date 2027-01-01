import YangEvenCuts.TransportMomentBounds
import YangEvenCuts.TransportGaussianNull
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
set_option maxHeartbeats 500000

noncomputable def transportTailSet (a b c t K:ℝ) (k:Bool):Set (ℝ×ℝ):=
  {p|K*Real.sqrt (transportVariance a b c k:ℝ)≤|t*transportCoord a b c k p|}

theorem transportTailSet_measurable (a b c t K:ℝ) (k:Bool):MeasurableSet (transportTailSet a b c t K k):=
  measurableSet_le measurable_const ((continuous_const.mul (transportCoord_continuous a b c k)).abs.measurable)

theorem transportTailSet_prob (a b c t K:ℝ) (k:Bool) (ht:0<t) (hK:0≤K) (hv:0<transportVariance a b c k):
    transportNormalProd.real (transportTailSet a b c t K k)≤2*Real.exp (-K^2/(2*t^2)):=by
  let V:=transportVariance a b c k
  let σ:=Real.sqrt (V:ℝ)
  let u:=K*σ/t
  have hσ:0<σ:=Real.sqrt_pos.2 (by exact_mod_cast hv)
  have hu:0≤u:=div_nonneg (mul_nonneg hK hσ.le) ht.le
  have hset:transportTailSet a b c t K k=(transportCoord a b c k) ⁻¹' {x:ℝ|u≤|x|}:=by
    ext p
    change K*σ≤|t*transportCoord a b c k p| ↔ u≤|transportCoord a b c k p|
    rw [abs_mul,abs_of_pos ht,div_le_iff₀ ht,mul_comm t]
  rw [hset,measureReal_def,←Measure.map_apply (transportCoord_continuous a b c k).measurable (measurableSet_le measurable_const continuous_abs.measurable),transportCoord_map,←measureReal_def]
  have h:=transport_gaussian_abs_tail V hv u hu
  have he: -u^2/(2*(V:ℝ))= -K^2/(2*t^2):=by
    unfold u
    rw [div_pow,mul_pow,Real.sq_sqrt (show 0≤(V:ℝ) from V.coe_nonneg)]
    have hV0:(V:ℝ)≠0:=ne_of_gt (by exact_mod_cast hv)
    field_simp [hV0]
  exact h.trans_eq (by rw [he])

theorem transportTailSet_prob_relaxed (a b c t K:ℝ) (k:Bool) (ht:0<t) (hK:0≤K) (hv:0<transportVariance a b c k):
    transportNormalProd.real (transportTailSet a b c t K k)≤2*Real.exp (-K^2/(4*t^2)):=by
  apply (transportTailSet_prob a b c t K k ht hK hv).trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  have h:0≤K^2/(4*t^2):=by positivity
  rw [show -K^2/(2*t^2)= -2*(K^2/(4*t^2)) by ring,show -K^2/(4*t^2)= -(K^2/(4*t^2)) by ring]
  linarith

theorem transportCoord_abs_integral (a b c:ℝ) (k:Bool) (hv:0<transportVariance a b c k):
    (∫ p,|transportCoord a b c k p| ∂transportNormalProd)≤Real.sqrt (transportVariance a b c k:ℝ):=by
  apply transport_abs_first_moment _ (transportCoord_integrable a b c k) (transportCoord_sq_integrable a b c k)
    _ (Real.sqrt_pos.2 (by exact_mod_cast hv))
  rw [transportCoord_sq_integral,Real.sq_sqrt (transportVariance a b c k).coe_nonneg]

theorem transportCoord_tail_abs_integral (a b c t K:ℝ) (k:Bool) (ht:0<t) (hK:0≤K) (hv:0<transportVariance a b c k):
    (∫ p in transportTailSet a b c t K k,|transportCoord a b c k p| ∂transportNormalProd)≤
      Real.sqrt (transportVariance a b c k:ℝ)*(2*Real.exp (-K^2/(4*t^2))):=by
  let δ:=2*Real.exp (-K^2/(4*t^2))
  have hδ:0<δ:=by unfold δ; positivity
  apply transport_abs_restricted_moment _ (transportCoord_integrable a b c k) (transportCoord_sq_integrable a b c k)
    _ δ (Real.sqrt_pos.2 (by exact_mod_cast hv)) hδ
  · rw [transportCoord_sq_integral,Real.sq_sqrt (transportVariance a b c k).coe_nonneg]
  · exact transportTailSet_measurable a b c t K k
  · apply (transportTailSet_prob a b c t K k ht hK hv).trans
    unfold δ
    rw [mul_pow,←Real.exp_nat_mul]
    norm_num
    have he:2*(-K^2/(4*t^2))= -K^2/(2*t^2):=by ring
    rw [he]
    linarith [Real.exp_pos (-K^2/(2*t^2))]
end YangEvenCuts
