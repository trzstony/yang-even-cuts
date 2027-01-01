import YangEvenCuts.TransportMomentBounds
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
set_option maxHeartbeats 500000
section
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]

theorem transport_error_expectation (E:Ω→ℂ) (hm:AEStronglyMeasurable E μ) (s:Set Ω) (hs:MeasurableSet s)
    (M B C P:ℝ) (hM:0≤M) (hB:0≤B) (hC:0≤C) (hP:μ.real s≤P)
    (he:∀ᵐ p ∂μ,‖E p‖≤M*(B+C*(s.indicator (fun _=>1) p))):
    ‖∫ p,E p ∂μ‖≤M*(B+C*P):=by
  let χ:Ω→ℝ:=s.indicator (fun _=>1)
  have hI:Integrable χ μ:=(integrable_const (1:ℝ)).indicator hs
  have hbound:Integrable (fun p=>M*(B+C*χ p)) μ:=
    ((integrable_const B).add (hI.const_mul C)).const_mul M
  have hE:Integrable E μ:=hbound.mono' hm he
  have hle: (∫ p,‖E p‖ ∂μ)≤∫ p,M*(B+C*χ p) ∂μ:=integral_mono_ae hE.norm hbound he
  have hχ:(∫ p,χ p ∂μ)=μ.real s:=by
    unfold χ
    rw [integral_indicator hs,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
  rw [integral_const_mul,integral_add (integrable_const _) (hI.const_mul C),integral_const,integral_const_mul,hχ] at hle
  simp [measureReal_def] at hle
  exact (norm_integral_le_integral_norm _).trans (hle.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hP hC)) hM))

theorem transport_error_weighted_expectation (X:Ω→ℝ) (hX:Integrable X μ)
    (E:Ω→ℂ) (hm:AEStronglyMeasurable E μ) (s:Set Ω) (hs:MeasurableSet s)
    (M B C σ δ:ℝ) (hM:0≤M) (hB:0≤B) (hC:0≤C)
    (hσ:(∫ p,|X p| ∂μ)≤σ) (hδ:(∫ p in s,|X p| ∂μ)≤σ*δ)
    (he:∀ᵐ p ∂μ,‖E p‖≤M*(B+C*(s.indicator (fun _=>1) p))):
    ‖∫ p,X p • E p ∂μ‖≤σ*M*(B+C*δ):=by
  let χ:Ω→ℝ:=s.indicator (fun _=>1)
  have hi:Integrable (s.indicator (fun p=>|X p|)) μ:=hX.abs.indicator hs
  have heq:(fun p=>|X p| * χ p)=(s.indicator (fun p=>|X p|)):=by
    funext p
    by_cases hp:p∈s <;> simp [χ,hp]
  have hbound:Integrable (fun p=>M*(B*|X p|+C*(s.indicator (fun p=>|X p|) p))) μ:=
    ((hX.abs.const_mul B).add (hi.const_mul C)).const_mul M
  have hb:∀ᵐ p ∂μ,‖X p • E p‖≤M*(B*|X p|+C*(s.indicator (fun p=>|X p|) p)):=by
    filter_upwards [he] with p hp
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _≤|X p| *(M*(B+C*χ p)):=mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      _=M*(B*|X p|+C*(|X p| * χ p)):=by ring
      _=_:=by rw [congrFun heq p]
  have hZ:Integrable (fun p=>X p • E p) μ:=hbound.mono' (hX.aestronglyMeasurable.smul hm) hb
  have hle: (∫ p,‖X p • E p‖ ∂μ)≤∫ p,M*(B*|X p|+C*(s.indicator (fun p=>|X p|) p)) ∂μ:=
    integral_mono_ae hZ.norm hbound hb
  rw [integral_const_mul,integral_add (hX.abs.const_mul B) (hi.const_mul C),
    integral_const_mul,integral_const_mul,integral_indicator hs] at hle
  apply (norm_integral_le_integral_norm _).trans (hle.trans _)
  calc
    _≤M*(B*σ+C*(σ*δ)):=mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hσ hB) (mul_le_mul_of_nonneg_left hδ hC)) hM
    _=_:=by ring
end
end YangEvenCuts
