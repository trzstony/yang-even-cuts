import YangEvenCuts.OneBodyExtendedTaylor

namespace YangEvenCuts

theorem oneBody_tilt_weights (γ A₀ θ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hA:0<A₀)
    (hz:0<oneBodyZ γ (A₀^4) θ) (hzγ:oneBodyZ γ (A₀^4) θ<γ) :
    let z:=oneBodyZ γ (A₀^4) θ
    let h:ℝ:=(Real.sqrt (1-z^2))⁻¹
    let u:=h*(γ-z)
    let v:=z*h
    0<u ∧ 0<v ∧ weightedA u v=A₀*Real.exp θ ∧
      weightedB u v=Real.sqrt γ ∧
      Real.log (dilationG u)=oneBodyL γ (A₀^4) θ := by
  let z:=oneBodyZ γ (A₀^4) θ
  let h:ℝ:=(Real.sqrt (1-z^2))⁻¹
  let u:=h*(γ-z)
  let v:=z*h
  have hz1:z<1:=hzγ.trans_le hγ1
  have hw:0<oneBodyW (A₀^4) θ:=mul_pos (pow_pos hA _) (Real.exp_pos _)
  have hzden:0<1-z^2:=by nlinarith [mul_pos (show 0<1-z by linarith) (show 0<1+z by linarith)]
  have H:=oneBody_inverse_parameters γ z hγ hγ1 hz hzγ
  change 0<u ∧ 0<v ∧ u*v<1 ∧ weightedB u v^2=γ ∧ weightedA u v^4=1-2*γ*z+γ^2 ∧
    (dilationG u)^2=(1-2*γ*z+γ^2)/(1-z^2) at H
  refine ⟨H.1,H.2.1,?_,?_,?_⟩
  · have hpow : weightedA u v ^ 4=(A₀*Real.exp θ)^4 := by
      rw [H.2.2.2.2.1,← oneBodyW_eq_z γ (A₀^4) θ hγ.ne',oneBodyW,mul_pow,← Real.exp_nat_mul]
      norm_num
    have hA0:0≤weightedA u v:=Real.sqrt_nonneg _
    exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (by positivity) hpow.le) (le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) hA0 hpow.ge)
  · exact le_antisymm
      (le_of_sq_le_sq (by rw [H.2.2.2.1,Real.sq_sqrt hγ.le]) (Real.sqrt_nonneg _))
      (le_of_sq_le_sq (by rw [H.2.2.2.1,Real.sq_sqrt hγ.le]) (Real.sqrt_nonneg _))
  · unfold oneBodyL
    change Real.log (dilationG u)=(1/2:ℝ)*Real.log (oneBodyW (A₀^4) θ/(1-z^2))
    rw [oneBodyW_eq_z γ (A₀^4) θ hγ.ne',← H.2.2.2.2.2,Real.log_pow]
    ring

end YangEvenCuts
