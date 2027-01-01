import YangEvenCuts.TransportRoundedTailMass
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators
set_option maxHeartbeats 400000
def transportRoundBox (m n:ℤ):Finset (ℤ×ℤ):=Finset.Icc (-m) m ×ˢ Finset.Icc (-n) n

theorem transportRoundBox_mem (m n:ℤ) (p:ℤ×ℤ):
    p∈transportRoundBox m n↔ |p.1|≤m ∧ |p.2|≤n:=by
  simp only [transportRoundBox,Finset.mem_product,Finset.mem_Icc,abs_le]

theorem transportRoundBox_sum (μ:Measure (ℝ×ℝ)) [IsProbabilityMeasure μ] (m n:ℤ) (hm:0≤m) (hn:0≤n):
    ∑ p∈transportRoundBox m n,transportRoundedMass μ m n p.1 p.2=1:=by
  unfold transportRoundBox
  rw [Finset.sum_product]
  exact transportRoundedMass_sum μ m n hm hn

theorem transportRoundBox_first_filter (μ:Measure (ℝ×ℝ)) (m n:ℤ) (P:ℤ→Prop) [DecidablePred P]:
    ∑ p∈(transportRoundBox m n).filter (fun p=>P p.1),transportRoundedMass μ m n p.1 p.2=
      ∑ l∈(Finset.Icc (-m) m).filter P,∑ j∈Finset.Icc (-n) n,transportRoundedMass μ m n l j:=by
  unfold transportRoundBox
  rw [Finset.sum_filter,Finset.sum_product,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h:P i <;> simp [h]

theorem transportRoundBox_second_filter (μ:Measure (ℝ×ℝ)) (m n:ℤ) (P:ℤ→Prop) [DecidablePred P]:
    ∑ p∈(transportRoundBox m n).filter (fun p=>P p.2),transportRoundedMass μ m n p.1 p.2=
      ∑ l∈Finset.Icc (-m) m,∑ j∈(Finset.Icc (-n) n).filter P,transportRoundedMass μ m n l j:=by
  unfold transportRoundBox
  rw [Finset.sum_filter,Finset.sum_product]
  simp_rw [Finset.sum_filter]

theorem transportRoundBox_bad_tail (a b c:ℝ) (ha:a≠0) (hc:c≠0) (m n:ℤ) (hm:0≤m) (hn:0≤n)
    (u v:ℝ) (hu:1≤u) (hv:1≤v):
    ∑ p∈(transportRoundBox m n).filter (fun p=>u < |(p.1:ℝ)| ∨ v < |(p.2:ℝ)|),
      transportRoundedMass (transportGaussianMeasure a b c) m n p.1 p.2≤
        2*Real.exp (-(u-1)^2/(2*a^2))+2*Real.exp (-(v-1)^2/(2*(b^2+c^2))):=by
  apply (transport_sum_filter_union_le _ _ (fun p _=>transportRoundedMass_nonneg _ _ _ _ _) _ _).trans
  rw [transportRoundBox_first_filter (transportGaussianMeasure a b c) m n (fun l:ℤ=>u < |(l:ℝ)|),transportRoundBox_second_filter (transportGaussianMeasure a b c) m n (fun j:ℤ=>v < |(j:ℝ)|)]
  exact add_le_add (transportRounded_tail_first_gaussian a b c ha m n hm hn u hu)
    (transportRounded_tail_second_gaussian a b c hc m n hm hn v hv)
end YangEvenCuts
