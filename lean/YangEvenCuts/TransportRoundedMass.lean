import YangEvenCuts.TransportRoundTail
import YangEvenCuts.TransportGaussianCenteredLaw
import YangEvenCuts.TransportRelativeError
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
set_option maxHeartbeats 500000

noncomputable def transportRoundedMass (μ:Measure (ℝ×ℝ)) (m n l j:ℤ):ℝ:=
  ∫ p,transportRoundWeight m l p.1*transportRoundWeight n j p.2 ∂μ

theorem transportRoundWeight_le_one (m l:ℤ) (hm:0≤m) (x:ℝ):transportRoundWeight m l x≤1:=by
  unfold transportRoundWeight
  have h:=transportFrac_bounds x
  split_ifs <;> linarith

theorem transportRoundedMass_integrable (μ:Measure (ℝ×ℝ)) [IsProbabilityMeasure μ]
    (m n l j:ℤ) (hm:0≤m) (hn:0≤n):
    Integrable (fun p=>transportRoundWeight m l p.1*transportRoundWeight n j p.2) μ:=by
  apply Integrable.of_bound (((transportRoundWeight_measurable m l).comp measurable_fst).mul
    ((transportRoundWeight_measurable n j).comp measurable_snd)).aestronglyMeasurable 1
  filter_upwards with p
  change ‖transportRoundWeight m l p.1*transportRoundWeight n j p.2‖≤1
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (transportRoundWeight_nonneg _ _ _) (transportRoundWeight_nonneg _ _ _))]
  calc
    _≤1*1:=mul_le_mul (transportRoundWeight_le_one m l hm p.1) (transportRoundWeight_le_one n j hn p.2)
      (transportRoundWeight_nonneg _ _ _) zero_le_one
    _=1:=by norm_num

theorem transportRoundedMass_nonneg (μ:Measure (ℝ×ℝ)) (m n l j:ℤ):
    0≤transportRoundedMass μ m n l j:=integral_nonneg (fun _=>mul_nonneg (transportRoundWeight_nonneg _ _ _) (transportRoundWeight_nonneg _ _ _))

theorem transportRoundedMass_sum (μ:Measure (ℝ×ℝ)) [IsProbabilityMeasure μ] (m n:ℤ) (hm:0≤m) (hn:0≤n):
    ∑ l∈Finset.Icc (-m) m,∑ j∈Finset.Icc (-n) n,transportRoundedMass μ m n l j=1:=by
  unfold transportRoundedMass
  simp_rw [←integral_finsetSum _ (fun j _=>transportRoundedMass_integrable μ m n _ j hm hn)]
  rw [←integral_finsetSum _ (fun l _=>integrable_finsetSum _ (fun j _=>transportRoundedMass_integrable μ m n l j hm hn))]
  have he:(fun p:ℝ×ℝ=>∑ l∈Finset.Icc (-m) m,∑ j∈Finset.Icc (-n) n,
      transportRoundWeight m l p.1*transportRoundWeight n j p.2)=fun _=>1:=by
    funext p
    simp_rw [←Finset.mul_sum,transportRoundWeight_sum n hn,mul_one,transportRoundWeight_sum m hm]
  rw [he]
  simp [measureReal_def]

theorem transportRoundedMass_expectation (μ:Measure (ℝ×ℝ)) [IsProbabilityMeasure μ]
    (m n:ℤ) (hm:0≤m) (hn:0≤n) (F:ℤ→ℤ→ℂ):
    (∫ p,(transportInterp2 m n F p.1 p.2) ∂μ)=
      ∑ l∈Finset.Icc (-m) m,∑ j∈Finset.Icc (-n) n,(transportRoundedMass μ m n l j:ℂ)*F l j:=by
  simp_rw [transportInterp2_round_sum m n hm hn]
  have hi (l j:ℤ):Integrable (fun p:ℝ×ℝ=>((transportRoundWeight m l p.1*transportRoundWeight n j p.2:ℝ):ℂ)*F l j) μ:=
    ((transportRoundedMass_integrable μ m n l j hm hn).ofReal).mul_const _
  rw [integral_finsetSum _ (fun l _=>integrable_finsetSum _ (fun j _=>hi l j))]
  simp_rw [integral_finsetSum _ (fun j _=>hi _ j),integral_mul_const]
  unfold transportRoundedMass
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact integral_ofReal

theorem transportRoundedMass_interior (r s t a b c:ℝ) (hr:0<r) (hs:0 < s) (ht:0 < t)
    (ha:0<a) (hc:0<c)
    (hR:a^2=r*(s+t)/(r+s+t)) (hS:b^2+c^2=s*(r+t)/(r+s+t))
    (hC:a*b= -r*s/(r+s+t)) (m n l j:ℤ) (hl:-m<l) (hl':l<m) (hj:-n<j) (hj':j<n):
    transportRoundedMass (transportGaussianMeasure a b c) m n l j=
      ∫ p:ℝ×ℝ,transportCenteredDensity r s t p.1 p.2*(transportHat l p.1*transportHat j p.2):=by
  unfold transportRoundedMass
  simp_rw [transportRoundWeight_interior m l hl hl',transportRoundWeight_interior n j hj hj']
  rw [transportGaussian_centered_law r s t a b c hr hs ht ha hc hR hS hC,
    integral_withDensity_eq_integral_toReal_smul ((transportCenteredDensity_continuous r s t).measurable.ennreal_ofReal)
      (Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with p
  rw [ENNReal.toReal_ofReal (transportCenteredDensity_nonneg r s t p.1 p.2 hr.le hs.le ht.le),smul_eq_mul]
end YangEvenCuts
