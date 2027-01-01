import YangEvenCuts.TransportGaussianMarginals
import YangEvenCuts.TransportRayIntegral
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
set_option maxHeartbeats 400000
theorem transport_gaussian_abs_tail (V:NNReal) (hV:0<V) (u:ℝ) (hu:0≤u):
    (gaussianReal 0 V).real {x:ℝ|u≤|x|}≤2*Real.exp (-u^2/(2*(V:ℝ))):=by
  have huSet:{x:ℝ|u≤|x|}⊆{x:ℝ|u≤x}∪{x:ℝ|x≤ -u}:=by
    intro x hx
    change u≤|x| at hx
    rw [le_abs] at hx
    rcases hx with h|h
    · exact Or.inl h
    · exact Or.inr (by change x≤-u; linarith)
  calc
    _≤(gaussianReal 0 V).real ({x:ℝ|u≤x}∪{x:ℝ|x≤ -u}):=measureReal_mono huSet
    _≤_+_:=measureReal_union_le _ _
    _≤_:=by linarith [transport_gaussian_tail_upper V hV u hu,transport_gaussian_tail_lower V hV u hu]

theorem transport_gaussian_coordinate_no_integer (a b c t:ℝ) (ha:a≠0) (hc:c≠0) (ht:t≠0):
    ∀ᵐ p ∂transportNormalProd,(∀ j:ℤ,(t • transportTriangular a b c p).1≠(j:ℝ)) ∧
       (∀ j:ℤ,(t • transportTriangular a b c p).2≠(j:ℝ)):=by
  simp only [transportTriangular_scale]
  apply Filter.Eventually.and
  · rw [ae_all_iff]
    intro j
    rw [ae_iff]
    have hM:=transportGaussian_marginal_first (t*a) (t*b) (t*c)
    let V:NNReal:=⟨(t*a)^2,sq_nonneg _⟩
    have hV:V≠0:=by
      intro h
      have hh:=congrArg NNReal.toReal h
      change (t*a)^2=0 at hh
      exact (pow_ne_zero _ (mul_ne_zero ht ha)) hh
    haveI:=nullSingletonClass_gaussianReal (μ:=0) hV
    have hmeas:Measurable (fun p=>(transportTriangular (t*a) (t*b) (t*c) p).1):=
      (continuous_fst.comp (transportTriangular (t*a) (t*b) (t*c)).continuous).measurable
    have he:transportNormalProd ((fun p=>(transportTriangular (t*a) (t*b) (t*c) p).1) ⁻¹' {(j:ℝ)})=0:=by
      rw [←Measure.map_apply hmeas (measurableSet_singleton _),hM]
      change gaussianReal 0 V {(j:ℝ)}=0
      simp
    convert he using 1
    congr 1
    ext p
    simp
  · rw [ae_all_iff]
    intro j
    rw [ae_iff]
    have hM:=transportGaussian_marginal_second (t*a) (t*b) (t*c)
    let V:NNReal:=⟨(t*b)^2+(t*c)^2,by positivity⟩
    have hV:V≠0:=by
      intro h
      have hh:=congrArg NNReal.toReal h
      change (t*b)^2+(t*c)^2=0 at hh
      have hpos:(t*c)^2>0:=sq_pos_of_ne_zero (mul_ne_zero ht hc)
      nlinarith [sq_nonneg (t*b)]
    haveI:=nullSingletonClass_gaussianReal (μ:=0) hV
    have hmeas:Measurable (fun p=>(transportTriangular (t*a) (t*b) (t*c) p).2):=
      (continuous_snd.comp (transportTriangular (t*a) (t*b) (t*c)).continuous).measurable
    have he:transportNormalProd ((fun p=>(transportTriangular (t*a) (t*b) (t*c) p).2) ⁻¹' {(j:ℝ)})=0:=by
      rw [←Measure.map_apply hmeas (measurableSet_singleton _),hM]
      change gaussianReal 0 V {(j:ℝ)}=0
      simp
    convert he using 1
    congr 1
    ext p
    simp
end YangEvenCuts
