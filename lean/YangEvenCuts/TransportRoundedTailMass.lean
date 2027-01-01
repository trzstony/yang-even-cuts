import YangEvenCuts.TransportRoundedMass
import YangEvenCuts.TransportGaussianNull
import YangEvenCuts.TransportMomentBounds
import YangEvenCuts.TransportMultiTail
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators
set_option maxHeartbeats 450000

theorem transportRounded_tail_first (μ:Measure (ℝ×ℝ)) [IsProbabilityMeasure μ] (m n:ℤ) (hm:0≤m) (hn:0≤n) (L:ℝ):
    ∑ l∈(Finset.Icc (-m) m).filter (fun l:ℤ=>L < |(l:ℝ)|),∑ j∈Finset.Icc (-n) n,transportRoundedMass μ m n l j≤
      μ.real {p:ℝ×ℝ|L-1≤ |p.1|}:=by
  classical
  let s:=(Finset.Icc (-m) m).filter (fun l:ℤ=>L < |(l:ℝ)|)
  let A: Set (ℝ×ℝ):={p|L-1≤ |p.1|}
  have hA:MeasurableSet A:=measurableSet_le measurable_const continuous_fst.abs.measurable
  unfold transportRoundedMass
  simp_rw [←integral_finsetSum _ (fun j _=>transportRoundedMass_integrable μ m n _ j hm hn)]
  rw [←integral_finsetSum _ (fun l _=>integrable_finsetSum _ (fun j _=>transportRoundedMass_integrable μ m n l j hm hn))]
  have hi:Integrable (fun p:ℝ×ℝ=>∑ l∈s,∑ j∈Finset.Icc (-n) n,
      transportRoundWeight m l p.1*transportRoundWeight n j p.2) μ:=
    integrable_finsetSum _ (fun l _=>integrable_finsetSum _ (fun j _=>transportRoundedMass_integrable μ m n l j hm hn))
  have hI:Integrable (A.indicator (fun _=>1:ℝ×ℝ→ℝ)) μ:=(integrable_const _).indicator hA
  have hh (p:ℝ×ℝ): (∑ l∈s,∑ j∈Finset.Icc (-n) n,transportRoundWeight m l p.1*transportRoundWeight n j p.2)≤
      A.indicator (fun _=>1) p:=by
    simp_rw [←Finset.mul_sum,transportRoundWeight_sum n hn,mul_one]
    exact transportRoundWeight_tail_pointwise m hm L p.1
  have h:=integral_mono hi hI hh
  rw [integral_indicator hA,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] at h
  exact h

theorem transportRoundedMass_swap (μ:Measure (ℝ×ℝ)) (m n l j:ℤ):
    transportRoundedMass μ m n l j=transportRoundedMass (μ.map Prod.swap) n m j l:=by
  unfold transportRoundedMass
  have hh:Measurable (fun p:ℝ×ℝ=>transportRoundWeight n j p.1*transportRoundWeight m l p.2):=
    ((transportRoundWeight_measurable n j).comp measurable_fst).mul ((transportRoundWeight_measurable m l).comp measurable_snd)
  rw [integral_map measurable_swap.aemeasurable hh.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with p
  exact mul_comm _ _

theorem transportRounded_tail_second (μ:Measure (ℝ×ℝ)) [IsProbabilityMeasure μ] (m n:ℤ) (hm:0≤m) (hn:0≤n) (L:ℝ):
    ∑ l∈Finset.Icc (-m) m,∑ j∈(Finset.Icc (-n) n).filter (fun j:ℤ=>L < |(j:ℝ)|),transportRoundedMass μ m n l j≤
      μ.real {p:ℝ×ℝ|L-1≤ |p.2|}:=by
  haveI:IsProbabilityMeasure (μ.map Prod.swap):=(Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  rw [Finset.sum_comm]
  simp_rw [transportRoundedMass_swap μ m n]
  apply (transportRounded_tail_first (μ.map Prod.swap) n m hn hm L).trans_eq
  rw [measureReal_def,Measure.map_apply measurable_swap (measurableSet_le measurable_const continuous_fst.abs.measurable),←measureReal_def]
  rfl

theorem transportRounded_tail_first_gaussian (a b c:ℝ) (ha:a≠0) (m n:ℤ) (hm:0≤m) (hn:0≤n)
    (L:ℝ) (hL:1≤L):
    ∑ l∈(Finset.Icc (-m) m).filter (fun l:ℤ=>L < |(l:ℝ)|),∑ j∈Finset.Icc (-n) n,
      transportRoundedMass (transportGaussianMeasure a b c) m n l j≤2*Real.exp (-(L-1)^2/(2*a^2)):=by
  apply (transportRounded_tail_first (transportGaussianMeasure a b c) m n hm hn L).trans
  rw [transportGaussianMeasure_map,measureReal_def,Measure.map_apply (transportTriangular a b c).continuous.measurable
    (measurableSet_le measurable_const continuous_fst.abs.measurable)]
  have he: ((transportTriangular a b c : (ℝ×ℝ)→L[ℝ] ℝ×ℝ) ⁻¹' {p:ℝ×ℝ|L-1≤ |p.1|})=
    (fun p=>(transportTriangular a b c p).1) ⁻¹' {u:ℝ|L-1≤ |u|}:=rfl
  rw [he,←Measure.map_apply (f:=fun p=>(transportTriangular a b c p).1) ((continuous_fst.comp (transportTriangular a b c).continuous).measurable)
    (measurableSet_le measurable_const continuous_abs.measurable),transportGaussian_marginal_first]
  let V:NNReal:=⟨a^2,sq_nonneg _⟩
  change (gaussianReal 0 V).real {u:ℝ|L-1≤ |u|}≤_
  have hV:0<V:=by change (0:ℝ)<a^2; exact sq_pos_of_ne_zero ha
  exact transport_gaussian_abs_tail V hV (L-1) (by linarith)

theorem transportRounded_tail_second_gaussian (a b c:ℝ) (hc:c≠0) (m n:ℤ) (hm:0≤m) (hn:0≤n)
    (L:ℝ) (hL:1≤L):
    ∑ l∈Finset.Icc (-m) m,∑ j∈(Finset.Icc (-n) n).filter (fun j:ℤ=>L < |(j:ℝ)|),
      transportRoundedMass (transportGaussianMeasure a b c) m n l j≤2*Real.exp (-(L-1)^2/(2*(b^2+c^2))):=by
  apply (transportRounded_tail_second (transportGaussianMeasure a b c) m n hm hn L).trans
  rw [transportGaussianMeasure_map,measureReal_def,Measure.map_apply (transportTriangular a b c).continuous.measurable
    (measurableSet_le measurable_const continuous_snd.abs.measurable)]
  have he: ((transportTriangular a b c : (ℝ×ℝ)→L[ℝ] ℝ×ℝ) ⁻¹' {p:ℝ×ℝ|L-1≤ |p.2|})=
    (fun p=>(transportTriangular a b c p).2) ⁻¹' {u:ℝ|L-1≤ |u|}:=rfl
  rw [he,←Measure.map_apply (f:=fun p=>(transportTriangular a b c p).2) ((continuous_snd.comp (transportTriangular a b c).continuous).measurable)
    (measurableSet_le measurable_const continuous_abs.measurable),transportGaussian_marginal_second]
  let V:NNReal:=⟨b^2+c^2,by positivity⟩
  change (gaussianReal 0 V).real {u:ℝ|L-1≤ |u|}≤_
  have hV:0<V:=by change (0:ℝ)<b^2+c^2; positivity [sq_pos_of_ne_zero hc]
  exact transport_gaussian_abs_tail V hV (L-1) (by linarith)
end YangEvenCuts
