import YangEvenCuts.RankOneMoments
import YangEvenCuts.GramSquareRoot
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def pairCentralProj (A:EndOp E) (R eps:ℝ):EndOp E:=
  spectralDiag A (fun z=>if 1-eps≤(z-1)/R ∧ (z-1)/R≤1+eps then 1 else 0)

theorem pairCentralProj_repr (A:EndOp E) (R eps:ℝ) (x:E) (i:Fin (Module.finrank ℂ E)) :
    (gramBasis A).repr (pairCentralProj A R eps x) i =
      if 1-eps≤gramEigenvalues A i/R ∧ gramEigenvalues A i/R≤1+eps
      then (gramBasis A).repr x i else 0 := by
  rw [pairCentralProj,spectralDiag_repr]
  simp only [add_sub_cancel_right]
  split_ifs <;> simp

theorem pairCentralProj_idem (A:EndOp E) (R eps:ℝ) (x:E) :
    pairCentralProj A R eps (pairCentralProj A R eps x)=pairCentralProj A R eps x := by
  apply (gramBasis A).repr.injective
  ext i
  simp only [pairCentralProj_repr]
  split_ifs <;> rfl

theorem pairCentralProj_err (A:EndOp E) (R eps:ℝ) (x:E) :
    ‖x-pairCentralProj A R eps x‖^2 =
      ∑ i,if 1-eps≤gramEigenvalues A i/R ∧ gramEigenvalues A i/R≤1+eps
           then 0 else spectralWeights A x i := by
  rw [←(gramBasis A).repr.norm_map,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl; intro i _
  rw [map_sub,PiLp.sub_apply,pairCentralProj_repr]
  split_ifs <;> simp [spectralWeights]

theorem pairCentral_gap (B R eps m:ℝ) (hB:0≤B) (hR:0<R)
    (he:0<eps) (he1:eps≤1) (hRinv:R⁻¹≤eps/8) (hm:|m-1|≤eps/8)
    (hout:¬(1-eps≤B/R ∧ B/R≤1+eps)) :
    eps/8≤|Real.sqrt (B+1)/Real.sqrt R-m| := by
  have hD:0≤Real.sqrt (B+1)/Real.sqrt R:=by positivity
  have hD2:(Real.sqrt (B+1)/Real.sqrt R)^2=B/R+R⁻¹:=by
    rw [div_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt hR.le,add_div,one_div]
  have hm' := abs_le.mp hm
  by_contra h
  have hh:=abs_lt.mp (lt_of_not_ge h)
  have hlow:1-eps/4 < Real.sqrt (B+1)/Real.sqrt R:=by linarith
  have hupp:Real.sqrt (B+1)/Real.sqrt R < 1+eps/4:=by linarith
  have hl:=pow_le_pow_left₀ (show 0≤1-eps/4 by linarith) hlow.le 2
  have hu:=pow_le_pow_left₀ hD hupp.le 2
  rw [hD2] at hl hu
  apply hout
  constructor
  · nlinarith [sq_nonneg eps]
  · nlinarith [mul_nonneg he.le (show 0≤1-eps by linarith),inv_nonneg.mpr hR.le]

theorem pairCentral_tail (A:EndOp E) (R eps m u:ℝ) (x:E)
    (hR:0<R) (he:0<eps) (he1:eps≤1) (hRinv:R⁻¹≤eps/8)
    (hm:|m-1|≤eps/8) (hu:0≤u)
    (hM:∑ i,spectralWeights A x i*Real.exp (u*|spectralRate A i/Real.sqrt R-m|)≤24) :
    ‖x-pairCentralProj A R eps x‖^2≤24*Real.exp (-u*eps/8) := by
  rw [pairCentralProj_err]
  have hpos:0<Real.exp (u*eps/8):=Real.exp_pos _
  have hprod:
      (∑ i,if 1-eps≤gramEigenvalues A i/R ∧ gramEigenvalues A i/R≤1+eps then 0 else spectralWeights A x i)*
        Real.exp (u*eps/8)≤24:=by
    rw [Finset.sum_mul]
    apply le_trans _ hM
    apply Finset.sum_le_sum; intro i _
    split_ifs with hi
    · simp [spectralWeights]; positivity
    · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hg:=pairCentral_gap (gramEigenvalues A i) R eps m (gramEigenvalues_nonneg A i) hR he he1 hRinv hm hi
      apply Real.exp_le_exp.mpr
      rw [show u*eps/8=u*(eps/8) by ring]
      exact mul_le_mul_of_nonneg_left hg hu
  have hh: _≤24/Real.exp (u*eps/8):=(le_div_iff₀ hpos).mpr hprod
  rw [div_eq_mul_inv,←Real.exp_neg] at hh
  convert hh using 2 <;> ring

end
end YangEvenCuts
