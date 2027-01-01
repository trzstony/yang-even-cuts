import YangEvenCuts.SubsetReturnErrorDefs
import YangEvenCuts.SubsetReturnRates
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 700000

theorem subsetReturn_major_compare (n r:ℕ) (hr:1≤r) (hn:3*r≤n)
    (h κ eps ε δ:ℝ) (hh:0≤h) (hκ:0≤κ) (heps:0≤eps) (hε:0≤ε) (hδ:0≤δ)
    (hκh:κ≤h) (hepsh:eps≤h) (hεh:ε≤h) (hδh:δ≤h)
    (hinv:1/Real.sqrt (r:ℝ)≤h):
    subsetCentralRate r κ≤subsetRateMajor h ∧
    subsetSelectError ε δ≤subsetSelectMajor h ∧
    subsetAlignError n r κ eps (subsetSelectError ε δ)≤subsetAlignMajor h ∧
    subsetReturnError n r κ (subsetAlignMajor h) (subsetSelectError ε δ)≤subsetReturnMajor h:=by
  let R:=particleR n r
  let C:=subsetPerpConstant
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hr1:1≤(r:ℝ):=by exact_mod_cast hr
  have hR:0<R:=(transport_particleR_min (by omega:0<r) (by omega:r<n)).1
  have hR2:(2/3:ℝ)*(r:ℝ)≤R:=(subsetCentral_R n r (by omega) hn).1
  have hs:0<Real.sqrt (r:ℝ):=Real.sqrt_pos.2 hr0
  have hRs:0<Real.sqrt R:=Real.sqrt_pos.2 hR
  have hS:Real.sqrt (r:ℝ)≤2*Real.sqrt R:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hR.le,Real.sq_sqrt hr0.le]
    nlinarith only [hR2]
  have hRat:Real.sqrt (r:ℝ)/Real.sqrt R≤2:=(div_le_iff₀ hRs).mpr hS
  have hinvR:1/Real.sqrt R≤2*h:=by
    calc
      _= (Real.sqrt (r:ℝ)/Real.sqrt R)*(1/Real.sqrt (r:ℝ)):=by field_simp
      _≤2*h:=mul_le_mul hRat hinv (by positivity) (by norm_num)
  have hmaj:=subsetMajor_positive h hh
  have hinv5:5/Real.sqrt (r:ℝ)≤5*h:=by
    rw [show 5/Real.sqrt (r:ℝ)=5*(1/Real.sqrt (r:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  have hrate:subsetCentralRate r κ≤subsetRateMajor h:=by
    unfold subsetCentralRate subsetRateMajor
    have H1:5/Real.sqrt (r:ℝ)≤5*h:=hinv5
    have H2:16*Real.exp 2*κ≤16*Real.exp 2*h:=mul_le_mul_of_nonneg_left hκh (by positivity)
    exact add_le_add (mul_le_mul H2 (by linarith) (by positivity) (by positivity)) H1
  have hselect:subsetSelectError ε δ≤subsetSelectMajor h:=by
    unfold subsetSelectError subsetSelectMajor
    have H:(4/3:ℝ)*(ε+δ)≤(8/3:ℝ)*h:=by linarith
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt H) (by norm_num)) H
  have hκr:Real.sqrt (24*κ/(r:ℝ))≤Real.sqrt (24*h):=by
    apply Real.sqrt_le_sqrt
    exact (div_le_iff₀ hr0).mpr (by
      nlinarith only [hκh,mul_le_mul_of_nonneg_left hr1 (show 0≤24*h by positivity)])
  have halign:subsetAlignError n r κ eps (subsetSelectError ε δ)≤subsetAlignMajor h:=by
    unfold subsetAlignError subsetAlignMajor
    have H:(Real.sqrt (24*κ/(r:ℝ))+C)/Real.sqrt R≤2*h*(Real.sqrt (24*h)+C):=by
      rw [div_eq_mul_inv]
      have H1:0≤C:=Real.sqrt_nonneg _
      -- use explicit commutation rather than syntactic addition order
      have H3:=mul_le_mul (show Real.sqrt (24*κ/(r:ℝ))+C≤Real.sqrt (24*h)+C by linarith)
        (show (Real.sqrt R)⁻¹≤2*h by simpa [one_div] using hinvR) (by positivity) (by positivity :0≤Real.sqrt (24*h)+C)
      nlinarith only [H3]
    change 2*(eps+5/Real.sqrt (r:ℝ)+10*subsetSelectError ε δ+subsetCentralRate r κ+
      (Real.sqrt (24*κ/(r:ℝ))+C)/Real.sqrt R)≤2*(h+5*h+10*subsetSelectMajor h+subsetRateMajor h+2*h*(Real.sqrt (24*h)+C))
    exact mul_le_mul_of_nonneg_left (by linarith only [hepsh,hinv5,hselect,hrate,H]) (by norm_num)
  let μ:=subsetAlignMajor h
  have hshift:Real.sqrt (r:ℝ)*subsetShiftError n r κ μ≤subsetShiftMajor h:=by
    unfold subsetShiftError subsetShiftMajor
    change Real.sqrt (r:ℝ)*((Real.sqrt (24*κ/(r:ℝ))+Real.sqrt (C^2+1)*Real.sqrt μ)/Real.sqrt R)≤_
    rw [show Real.sqrt (r:ℝ)*((Real.sqrt (24*κ/(r:ℝ))+Real.sqrt (C^2+1)*Real.sqrt μ)/Real.sqrt R)=
      (Real.sqrt (r:ℝ)/Real.sqrt R)*(Real.sqrt (24*κ/(r:ℝ))+Real.sqrt (C^2+1)*Real.sqrt μ) by ring]
    have H:=mul_le_mul hRat (show Real.sqrt (24*κ/(r:ℝ))+Real.sqrt (C^2+1)*Real.sqrt μ≤Real.sqrt (24*h)+Real.sqrt (C^2+1)*Real.sqrt μ by linarith)
      (by positivity) (by norm_num:0≤(2:ℝ))
    exact H
  refine ⟨hrate,hselect,halign,?_⟩
  unfold subsetReturnError subsetReturnMajor
  change Real.sqrt (2*(subsetSelectError ε δ+136*Real.sqrt (r:ℝ)*subsetShiftError n r κ μ))+16*Real.sqrt (r:ℝ)*subsetShiftError n r κ μ≤_
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    nlinarith only [hselect,hshift]
  · nlinarith only [hshift]

end YangEvenCuts
