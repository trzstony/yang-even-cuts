import YangEvenCuts.EnvelopeFractionWeights
import YangEvenCuts.OneBodyTaylor

namespace YangEvenCuts

noncomputable def oneBodyGamma (b c:ℝ):ℝ := Real.sqrt (b*(1-b)/(c*(1-c)))

/-- Direct inverse parameterization of the weighted wedge estimate,
with the second input's weight fixed. -/
theorem oneBody_inverse_parameters (γ z:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hz:0<z) (hzγ:z<γ) :
    let h:ℝ := (Real.sqrt (1-z^2))⁻¹
    let v:=z*h
    let u:=h*(γ-z)
    0<u ∧ 0<v ∧ u*v<1 ∧ weightedB u v^2=γ ∧
      weightedA u v^4=1-2*γ*z+γ^2 ∧
      (dilationG u)^2=(1-2*γ*z+γ^2)/(1-z^2) := by
  let h:ℝ := (Real.sqrt (1-z^2))⁻¹
  let v:=z*h
  let u:=h*(γ-z)
  have hz1:z<1:=hzγ.trans_le hγ1
  have hz2:0<1-z^2:=by nlinarith [mul_pos (show 0<1-z by linarith) (show 0<1+z by linarith)]
  have hh:0<h:=inv_pos.mpr (Real.sqrt_pos.2 hz2)
  have hu:0<u:=mul_pos hh (by linarith)
  have hv:0<v:=mul_pos hz hh
  have hh2:h^2=(1-z^2)⁻¹:=by unfold h; rw [inv_pow,Real.sq_sqrt hz2.le]
  have hH:dilationH v=h:=by
    apply le_antisymm
    all_goals
      apply le_of_sq_le_sq _ (by first | exact hh.le | exact (dilationH_pos v).le)
      rw [dilationH_sq,show v^2=z^2*h^2 by unfold v; ring,hh2]
      field_simp
      <;> ring_nf <;> norm_num
  have huv:u*v<1:=by
    have he:u*v=(γ-z)*z/(1-z^2):=by
      unfold u v
      rw [show h*(γ-z)*(z*h)=(γ-z)*z*h^2 by ring,hh2,div_eq_mul_inv]
    rw [he,div_lt_one hz2]
    have hlt:=mul_lt_mul_of_pos_right hz1 hγ
    nlinarith
  have hg2:(dilationG u)^2=(1-2*γ*z+γ^2)/(1-z^2):=by
    rw [dilationG_sq,show u^2=h^2*(γ-z)^2 by unfold u; ring,hh2]
    field_simp
    ring
  refine ⟨hu,hv,huv,?_,?_,hg2⟩
  · change weightedB u v^2=γ
    unfold weightedB
    rw [Real.sq_sqrt (div_nonneg (add_nonneg hu.le hv.le) (dilationH_pos _).le),hH]
    change (h*(γ-z)+z*h)/h=γ
    field_simp [hh.ne']
    ring
  · change weightedA u v^4=_
    unfold weightedA
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (div_nonneg (dilationG_pos _).le (dilationH_pos _).le),div_pow,hg2,hH,hh2]
    field_simp <;> ring

theorem oneBodyGamma_pos_le_one (a b c:ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (h:a+b+c=1)
    (hbc:b≤c) : 0<oneBodyGamma b c ∧ oneBodyGamma b c≤1 := by
  have hb1:b<1:=by linarith
  have hc1:c<1:=by linarith
  unfold oneBodyGamma
  refine ⟨Real.sqrt_pos.2 (by positivity),?_⟩
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Real.sq_sqrt (by positivity),one_pow,div_le_one (mul_pos hc (by linarith))]
  have hh:=mul_nonneg (sub_nonneg.mpr hbc) ha.le
  rw [show a=1-b-c by linarith] at hh
  nlinarith only [hh]

end YangEvenCuts
