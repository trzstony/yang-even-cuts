import YangEvenCuts.TransportDerivativeNumeric
namespace YangEvenCuts
open MeasureTheory Set Filter
open scoped Interval
set_option maxHeartbeats 500000
theorem transportScale_nonneg_le (eps σ t:ℝ) (he:0<eps) (hσ:0<σ) (ht:0≤t):
    0≤transportScale eps σ t ∧ transportScale eps σ t≤eps:=by
  by_cases hz:t=0
  · subst t
    unfold transportScale
    rw [if_pos (inv_nonneg.mpr (mul_nonneg he.le hσ.le))]
    exact ⟨he.le,le_rfl⟩
  · rw [transportScale_eq_min he hσ (lt_of_le_of_ne ht (Ne.symm hz))]
    exact ⟨le_min he.le (inv_nonneg.mpr (mul_nonneg ht hσ.le)), min_le_left _ _⟩

theorem transportScale_measurable (eps σ:ℝ):Measurable (transportScale eps σ):=by
  unfold transportScale
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    ((measurable_id.mul measurable_const).inv)

theorem transport_scale_sq_integrable (eps σ:ℝ) (he:0<eps) (hσ:0<σ):
    IntervalIntegrable (fun t=>σ*(transportScale eps σ t)^2) volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply Integrable.of_bound ((measurable_const.mul ((transportScale_measurable eps σ).pow_const 2)).aestronglyMeasurable)
    (σ*eps^2)
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t ht
  have h:=transportScale_nonneg_le eps σ t he hσ ht.1.le
  change |σ*(transportScale eps σ t)^2|≤σ*eps^2
  rw [abs_of_nonneg (mul_nonneg hσ.le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2 2) hσ.le

theorem transport_scale_tail_integrable (eps σ K:ℝ) (he:0<eps) (hσ:0<σ):
    IntervalIntegrable (fun t=>σ*transportScale eps σ t*Real.exp (-(K^2/4)/t^2)) volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply Integrable.of_bound (((measurable_const.mul (transportScale_measurable eps σ)).mul (by fun_prop)).aestronglyMeasurable) (σ*eps)
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t ht
  have h:=transportScale_nonneg_le eps σ t he hσ ht.1.le
  have hExp:Real.exp (-(K^2/4)/t^2)≤1:=Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
  change |σ*transportScale eps σ t*Real.exp (-(K^2/4)/t^2)|≤σ*eps
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hσ.le h.1) (Real.exp_nonneg _))]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h.2 hσ.le) hExp (Real.exp_nonneg _) (by positivity)).trans_eq (by ring)

noncomputable def transportHeatEnvelope (ρ K eps σ τ t:ℝ):ℝ:=
  (1+2*transportDerivativeCost)*transportGaussianCost^2*ρ*
    ( 
     36096*K*Real.sqrt eps*(1+transportDerivativeCost)+
       2*Real.exp transportDerivativeCost*transportDerivativeCost^2*
         (σ*(transportScale eps σ t)^2+τ*(transportScale eps τ t)^2)+
       2*transportDerivativeCost*
         (σ*transportScale eps σ t*Real.exp (-(K^2/4)/t^2)+τ*transportScale eps τ t*Real.exp (-(K^2/4)/t^2)))

theorem transportHeatEnvelope_integrable (ρ K eps σ τ:ℝ) (he:0<eps) (hσ:0<σ) (hτ:0<τ):
    IntervalIntegrable (transportHeatEnvelope ρ K eps σ τ) volume 0 1:=by
  unfold transportHeatEnvelope
  apply IntervalIntegrable.const_mul
  apply IntervalIntegrable.add
  · apply IntervalIntegrable.add
    · exact intervalIntegrable_const
    · exact ((transport_scale_sq_integrable eps σ he hσ).add (transport_scale_sq_integrable eps τ he hτ)).const_mul _
  · exact ((transport_scale_tail_integrable eps σ K he hσ).add (transport_scale_tail_integrable eps τ K he hτ)).const_mul _

theorem transportHeatEnvelope_integral (ρ K eps σ τ:ℝ) (hρ:0≤ρ) (he:0<eps) (hσ:0<σ) (hτ:0<τ) (hK:1≤K^2/4):
    (∫ t in (0:ℝ)..1,transportHeatEnvelope ρ K eps σ τ t)≤
      (1+2*transportDerivativeCost)*transportGaussianCost^2*ρ*
      (36096*K*Real.sqrt eps*(1+transportDerivativeCost)+8*Real.exp transportDerivativeCost*transportDerivativeCost^2*eps+
        2*transportDerivativeCost*Real.exp (-(K^2/4))):=by
  unfold transportHeatEnvelope
  have h₁:=transport_scale_sq_integrable eps σ he hσ
  have h₂:=transport_scale_sq_integrable eps τ he hτ
  have h₃:=transport_scale_tail_integrable eps σ K he hσ
  have h₄:=transport_scale_tail_integrable eps τ K he hτ
  have h₅:IntervalIntegrable (fun t=>2*Real.exp transportDerivativeCost*transportDerivativeCost^2*
      (σ*(transportScale eps σ t)^2+τ*(transportScale eps τ t)^2)) volume 0 1:=(h₁.add h₂).const_mul _
  have h₆:IntervalIntegrable (fun t=>2*transportDerivativeCost*
      (σ*transportScale eps σ t*Real.exp (-(K^2/4)/t^2)+τ*transportScale eps τ t*Real.exp (-(K^2/4)/t^2))) volume 0 1:=(h₃.add h₄).const_mul _
  have he₅:(∫ t in (0:ℝ)..1,2*Real.exp transportDerivativeCost*transportDerivativeCost^2*
      (σ*(transportScale eps σ t)^2+τ*(transportScale eps τ t)^2))=
      2*Real.exp transportDerivativeCost*transportDerivativeCost^2*
        ((∫ t in (0:ℝ)..1,σ*(transportScale eps σ t)^2)+(∫ t in (0:ℝ)..1,τ*(transportScale eps τ t)^2)):=by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add h₁ h₂]
  have he₆:(∫ t in (0:ℝ)..1,2*transportDerivativeCost*
      (σ*transportScale eps σ t*Real.exp (-(K^2/4)/t^2)+τ*transportScale eps τ t*Real.exp (-(K^2/4)/t^2)))=
      2*transportDerivativeCost*((∫ t in (0:ℝ)..1,σ*transportScale eps σ t*Real.exp (-(K^2/4)/t^2))+
        (∫ t in (0:ℝ)..1,τ*transportScale eps τ t*Real.exp (-(K^2/4)/t^2))) :=by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add h₃ h₄]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (intervalIntegrable_const.add h₅) h₆,
      intervalIntegral.integral_add intervalIntegrable_const h₅,intervalIntegral.integral_const,he₅,he₆]
  simp only [sub_zero,one_smul]
  have hh₁:=transport_square_integral he hσ
  have hh₂:=transport_square_integral he hτ
  have hh₃:=transport_gaussian_tail_integral he hσ hK
  have hh₄:=transport_gaussian_tail_integral he hτ hK
  apply mul_le_mul_of_nonneg_left _ (by positivity [transportDerivativeCost_pos])
  have hab:=mul_le_mul_of_nonneg_left (add_le_add hh₁ hh₂) (show 0≤2*Real.exp transportDerivativeCost*transportDerivativeCost^2 by positivity)
  have hcd:=mul_le_mul_of_nonneg_left (add_le_add hh₃ hh₄) (show 0≤2*transportDerivativeCost by positivity [transportDerivativeCost_pos])
  nlinarith only [hab,hcd]
theorem transportHeatEnvelope_uniform (ρ K eps σ τ t:ℝ) (hρ:0≤ρ) (he:0<eps) (hσ:0<σ) (hτ:0<τ) (ht:0≤t):
    transportHeatEnvelope ρ K eps σ τ t≤
      (1+2*transportDerivativeCost)*transportGaussianCost^2*ρ*
      (36096*K*Real.sqrt eps*(1+transportDerivativeCost)+2*Real.exp transportDerivativeCost*transportDerivativeCost^2*(σ*eps^2+τ*eps^2)+
        2*transportDerivativeCost*(σ*eps+τ*eps)):=by
  have h₁:=transportScale_nonneg_le eps σ t he hσ ht
  have h₂:=transportScale_nonneg_le eps τ t he hτ ht
  have hexp:Real.exp (-(K^2/4)/t^2)≤1:=Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
  have hs:σ*transportScale eps σ t*Real.exp (-(K^2/4)/t^2)≤σ*eps:=by
    calc
      _≤(σ*eps)*1:=mul_le_mul (mul_le_mul_of_nonneg_left h₁.2 hσ.le) hexp (Real.exp_nonneg _) (by positivity)
      _=_:=by ring
  have hτ':τ*transportScale eps τ t*Real.exp (-(K^2/4)/t^2)≤τ*eps:=by
    calc
      _≤(τ*eps)*1:=mul_le_mul (mul_le_mul_of_nonneg_left h₂.2 hτ.le) hexp (Real.exp_nonneg _) (by positivity)
      _=_:=by ring
  unfold transportHeatEnvelope
  apply mul_le_mul_of_nonneg_left _ (by positivity [transportDerivativeCost_pos])
  apply add_le_add
  · apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.1 h₁.2 2) hσ.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂.1 h₂.2 2) hτ.le)
  · exact mul_le_mul_of_nonneg_left (add_le_add hs hτ') (by positivity [transportDerivativeCost_pos])
end YangEvenCuts
