import YangEvenCuts.OneBodyStart
import YangEvenCuts.EnvelopeExactConstant

namespace YangEvenCuts

theorem oneBody_baseline (a b c:ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (h:a+b+c=1) :
    let u:=fractionU a b c
    let v:=fractionU₂ a b c
    let A₀:=weightedA u v
    let B₀:=weightedB u v
    let γ:=oneBodyGamma b c
    let w₀:=A₀^4
    0<A₀ ∧ 0<B₀ ∧ B₀=Real.sqrt γ ∧
      0<oneBodyZ γ w₀ 0 ∧ oneBodyZ γ w₀ 0<γ ∧
      oneBodyLprime γ w₀ 0=2*a ∧ oneBodyL γ w₀ 0=Real.log (dilationG u) := by
  let u:=fractionU a b c
  let v:=fractionU₂ a b c
  let A₀:=weightedA u v
  let B₀:=weightedB u v
  let γ:=oneBodyGamma b c
  let w₀:=A₀^4
  let z:=v/dilationH v
  have ha1:a<1:=by linarith
  have hb1:b<1:=by linarith
  have hc1:c<1:=by linarith
  have hγ:0<γ:=Real.sqrt_pos.2 (by positivity)
  have H:=fractionWeights_exact a b c ha hb hc h
  change 0<u ∧ 0<v ∧ u*v<1 ∧ (dilationG u)^2=(1-a)*(1-b)/c ∧
    A₀=fractionV a/fractionV c ∧ B₀=fractionV b/fractionV c at H
  have hA:0<A₀:=by rw [H.2.2.2.2.1]; exact div_pos (fractionV_pos _ ha ha1) (fractionV_pos _ hc hc1)
  have hB:0<B₀:=by rw [H.2.2.2.2.2]; exact div_pos (fractionV_pos _ hb hb1) (fractionV_pos _ hc hc1)
  have hB4:B₀^4=b*(1-b)/(c*(1-c)):=by rw [H.2.2.2.2.2,div_pow,fractionV_four _ hb hb1,fractionV_four _ hc hc1]
  have hBγ:B₀=Real.sqrt γ := by
    have he:B₀^4=(Real.sqrt γ)^4:=by
      rw [hB4,show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hγ.le]
      unfold γ oneBodyGamma
      rw [Real.sq_sqrt (by positivity)]
    exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (Real.sqrt_nonneg _) he.le)
      (le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) hB.le he.ge)
  have hw:w₀=a*(1-a)/(c*(1-c)):=by unfold w₀; rw [H.2.2.2.2.1,div_pow,fractionV_four _ ha ha1,fractionV_four _ hc hc1]
  have hzH:=oneBody_starting_slope a b c ha hb hc h
  change 0<z ∧ z<γ ∧ z<1 ∧ a*(1-a)/(c*(1-c))=1-2*γ*z+γ^2 ∧
    oneBodyLprime γ (a*(1-a)/(c*(1-c))) 0=2*a at hzH
  have hW:oneBodyW w₀ 0=w₀:=by simp [oneBodyW]
  have hZ:oneBodyZ γ w₀ 0=z:=by
    rw [oneBodyZ,hW,hw,hzH.2.2.2.1]
    field_simp [hγ.ne']
    ring
  refine ⟨hA,hB,hBγ,by rw [hZ]; exact hzH.1,by rw [hZ]; exact hzH.2.1,
    by change oneBodyLprime γ w₀ 0=2*a; rw [hw]; exact hzH.2.2.2.2,?_⟩
  have hzden:1-z^2=((dilationH v)^2)⁻¹ := by
    unfold z
    rw [div_pow,dilationH_sq]
    field_simp [show (1+v^2:ℝ)≠0 by positivity]
    ring
  have he:w₀/(1-z^2)=(dilationG u)^2 := by
    rw [hzden,div_inv_eq_mul]
    unfold w₀ A₀ weightedA
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (div_nonneg (dilationG_pos _).le (dilationH_pos _).le),div_pow]
    field_simp [(dilationH_pos v).ne']
  unfold oneBodyL
  rw [hW,hZ,he,Real.log_pow]
  ring

end YangEvenCuts
