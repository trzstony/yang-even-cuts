import YangEvenCuts.TransportChebMoments
namespace YangEvenCuts
open MeasureTheory Set Filter
set_option maxHeartbeats 450000

def transportChebWindow (R S T:ℝ):Set (ℝ×ℝ):=
  {p:ℝ×ℝ | |p.1|≤4*Real.sqrt R ∧ |p.2|≤4*Real.sqrt S ∧ |p.1+p.2|≤4*Real.sqrt T}

noncomputable def transportChebPenalty (R S T:ℝ) (p:ℝ×ℝ):ℝ:=
  (p.1^2/R+p.2^2/S+(p.1+p.2)^2/T)/16

theorem transportChebWindow_measurable (R S T:ℝ):MeasurableSet (transportChebWindow R S T):=by
  unfold transportChebWindow
  exact (measurableSet_le continuous_fst.abs.measurable measurable_const).inter
    ((measurableSet_le continuous_snd.abs.measurable measurable_const).inter
      (measurableSet_le (continuous_fst.add continuous_snd).abs.measurable measurable_const))

theorem transportChebPenalty_nonneg (R S T:ℝ) (hR:0≤R) (hS:0≤S) (hT:0≤T) (p:ℝ×ℝ):
    0≤transportChebPenalty R S T p:=by unfold transportChebPenalty; positivity

theorem transportChebPenalty_outside (R S T:ℝ) (hR:0<R) (hS:0<S) (hT:0<T) (p:ℝ×ℝ)
    (hp:p∉transportChebWindow R S T):1≤transportChebPenalty R S T p:=by
  have h (x V:ℝ) (hV:0<V) (hx:4*Real.sqrt V < |x|):16≤x^2/V:=by
    apply (le_div_iff₀ hV).2
    have hh:=pow_le_pow_left₀ (by positivity:0≤4*Real.sqrt V) hx.le 2
    rw [mul_pow,Real.sq_sqrt hV.le,sq_abs] at hh
    norm_num at hh
    exact hh
  have h₁:0≤p.1^2/R:=by positivity
  have h₂:0≤p.2^2/S:=by positivity
  have h₃:0≤(p.1+p.2)^2/T:=by positivity
  have hh':¬(|p.1|≤4*Real.sqrt R ∧ |p.2|≤4*Real.sqrt S ∧ |p.1+p.2|≤4*Real.sqrt T):=hp
  have hd:4*Real.sqrt R < |p.1| ∨ 4*Real.sqrt S < |p.2| ∨ 4*Real.sqrt T < |p.1+p.2|:=by
    by_contra! hn
    exact hh' hn
  unfold transportChebPenalty
  rcases hd with hR'|hS'|hT'
  · linarith only [h p.1 R hR hR',h₂,h₃]
  · linarith only [h p.2 S hS hS',h₁,h₃]
  · linarith only [h (p.1+p.2) T hT hT',h₁,h₂]

theorem transportChebPenalty_integral (a b c R S T:ℝ) (hR:0<R) (hS:0<S) (hT:0<T)
    (ha:a^2=R) (hb:b^2+c^2=S) (hc:(a+b)^2+c^2=T):
    Integrable (transportChebPenalty R S T) (transportGaussianMeasure a b c) ∧
      (∫ p,transportChebPenalty R S T p ∂transportGaussianMeasure a b c)=3/16:=by
  obtain ⟨h₁,h₂,h₃⟩:=transportGaussian_three_sq_integrable a b c
  have h₁':Integrable (fun p:ℝ×ℝ=>p.1^2/R) (transportGaussianMeasure a b c):=h₁.div_const R
  have h₂':Integrable (fun p:ℝ×ℝ=>p.2^2/S) (transportGaussianMeasure a b c):=h₂.div_const S
  have h₃':Integrable (fun p:ℝ×ℝ=>(p.1+p.2)^2/T) (transportGaussianMeasure a b c):=h₃.div_const T
  refine ⟨((h₁'.add h₂').add h₃').div_const 16,?_⟩
  obtain ⟨he₁,he₂,he₃⟩:=transportGaussian_three_sq_integrals a b c
  unfold transportChebPenalty
  rw [integral_div]
  rw [integral_add (show Integrable (fun p:ℝ×ℝ=>p.1^2/R+p.2^2/S) _ from h₁'.add h₂') h₃',integral_add h₁' h₂',integral_div,integral_div,integral_div,he₁,he₂,he₃,ha,hb,hc]
  field_simp <;> norm_num


theorem transportChebWindow_mass (a b c R S T:ℝ) (hR:0<R) (hS:0<S) (hT:0<T)
    (ha:a^2=R) (hb:b^2+c^2=S) (hc:(a+b)^2+c^2=T):
    (13/16:ℝ)≤(transportGaussianMeasure a b c).real (transportChebWindow R S T):=by
  let μ:=transportGaussianMeasure a b c
  let W:=transportChebWindow R S T
  have hW:MeasurableSet W:=transportChebWindow_measurable _ _ _
  obtain ⟨hi,hint⟩:=transportChebPenalty_integral a b c R S T hR hS hT ha hb hc
  have hbad:μ.real Wᶜ≤3/16:=by
    have hh:=integral_mono_ae (integrable_const (μ:=μ.restrict Wᶜ) (1:ℝ)) hi.restrict
      (by filter_upwards [ae_restrict_mem hW.compl] with p hp
          exact transportChebPenalty_outside R S T hR hS hT p hp)
    rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one] at hh
    exact hh.trans ((setIntegral_le_integral hi (Eventually.of_forall (transportChebPenalty_nonneg R S T hR.le hS.le hT.le))).trans_eq hint)
  have he:=measureReal_add_measureReal_compl (μ:=μ) hW
  rw [probReal_univ] at he
  linarith only [hbad,he]

theorem transportCheb_select (a b c R S T:ℝ) (hR:0<R) (hS:0<S) (hT:0<T)
    (ha:a^2=R) (hb:b^2+c^2=S) (hc:(a+b)^2+c^2=T)
    (F:ℝ×ℝ→ℂ) (hF:Integrable F (transportGaussianMeasure a b c)) (hFn:∀ p,‖F p‖≤1)
    (ε:ℝ) (hε:0<ε)
    (hmean:1-ε≤(∫ p,F p ∂transportGaussianMeasure a b c).re):
    ∃ p∈transportChebWindow R S T,1-2*ε≤(F p).re:=by
  let μ:=transportGaussianMeasure a b c
  let W:=transportChebWindow R S T
  let D:=fun p=>1-(F p).re
  have hW:MeasurableSet W:=transportChebWindow_measurable _ _ _
  have hD:∀ p,0≤D p:=fun p=>sub_nonneg.mpr ((Complex.re_le_norm _).trans (hFn p))
  have hi:Integrable D μ:=(integrable_const _).sub hF.re
  have hdi:(∫ p,D p ∂μ)≤ε:=by
    unfold D
    have hre:Integrable (fun p=>(F p).re) μ:=hF.re
    have hconst:Integrable (fun _ :ℝ×ℝ => (1:ℝ)) μ:=integrable_const _
    have hev:(∫ p,(F p).re ∂μ)=(∫ p,F p ∂μ).re:=by exact integral_re hF
    rw [integral_sub hconst hre,integral_const,hev]
    simp only [probReal_univ,smul_eq_mul,one_mul]
    exact sub_le_comm.mp hmean
  by_contra! hn
  have hh:=integral_mono_ae (integrable_const (μ:=μ.restrict W) (2*ε)) hi.restrict
    (by filter_upwards [ae_restrict_mem hW] with p hp
        unfold D; linarith only [hn p hp])
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hh
  have hWmass:=transportChebWindow_mass a b c R S T hR hS hT ha hb hc
  have htotal:=hh.trans ((setIntegral_le_integral hi (Eventually.of_forall hD)).trans hdi)
  have hlow:=mul_le_mul_of_nonneg_right hWmass (show 0≤2*ε by positivity)
  nlinarith only [htotal,hlow,hε]

end YangEvenCuts
