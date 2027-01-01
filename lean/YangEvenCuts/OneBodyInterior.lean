import YangEvenCuts.OneBodyWeightNorm
import YangEvenCuts.OneBodyWeightedSlot
import YangEvenCuts.OneBodyBaseline
import YangEvenCuts.OneBodyTiltWeights

namespace YangEvenCuts
open scoped BigOperators
section
variable {r s t:ℕ}
local notation "d" => 2*(r+s+t)

theorem oneBody_interior_raw (hr:0<r) (hs:0<s) (ht:0<t) (hst:s≤t)
    (x:HilbertForm d (2*r)) (y:HilbertForm d (2*s)) (z:HilbertForm d (2*t))
    (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t))
    (θ:Fin d→ℝ)
    (hInterior:let a:=slotFraction (r+s+t) r
      let b:=slotFraction (r+s+t) s
      let c:=slotFraction (r+s+t) t
      let γ:=oneBodyGamma b c
      let A₀:=weightedA (fractionU a b c) (fractionU₂ a b c)
      ∀ i,0<oneBodyZ γ (A₀^4) (θ i) ∧ oneBodyZ γ (A₀^4) (θ i)<γ) :
    let a:=slotFraction (r+s+t) r
    let b:=slotFraction (r+s+t) s
    let c:=slotFraction (r+s+t) t
    let γ:=oneBodyGamma b c
    let w₀:=(weightedA (fractionU a b c) (fractionU₂ a b c))^4
    tiltNormSq θ x≤weightedEnvelope r s t/maximalVolumeSq d (2*r) (2*s) (2*t)*
      Real.exp ((∑ i:Fin d,oneBodyL γ w₀ (θ i))-(d:ℝ)*oneBodyL γ w₀ 0) := by
  let n:=r+s+t
  let a:=slotFraction n r
  let b:=slotFraction n s
  let c:=slotFraction n t
  let γ:=oneBodyGamma b c
  let u₀:=fractionU a b c
  let v₀:=fractionU₂ a b c
  let A₀:=weightedA u₀ v₀
  let B₀:=weightedB u₀ v₀
  let w₀:=A₀^4
  let ζ:=fun i=>oneBodyZ γ w₀ (θ i)
  let H:=fun i=>(Real.sqrt (1-(ζ i)^2))⁻¹
  let u:=fun i=>H i*(γ-ζ i)
  let v:=fun i=>ζ i*H i
  have hn:0<n:=by unfold n; omega
  have ha:=slotFraction_pos n r hr hn
  have hb:=slotFraction_pos n s hs hn
  have hc:=slotFraction_pos n t ht hn
  have habc:a+b+c=1:=slotFraction_sum r s t hn
  have hbc:b≤c:=by unfold b c slotFraction; gcongr
  have hγ:=oneBodyGamma_pos_le_one a b c ha hb hc habc hbc
  have hbase:=oneBody_baseline a b c ha hb hc habc
  change 0<A₀ ∧ 0<B₀ ∧ B₀=Real.sqrt γ ∧ 0<oneBodyZ γ w₀ 0 ∧ oneBodyZ γ w₀ 0<γ ∧
      oneBodyLprime γ w₀ 0=2*a ∧ oneBodyL γ w₀ 0=Real.log (dilationG u₀) at hbase
  have hweights (i:Fin d):0<u i ∧ 0<v i ∧ weightedA (u i) (v i)=A₀*Real.exp (θ i) ∧
      weightedB (u i) (v i)=Real.sqrt γ ∧ Real.log (dilationG (u i))=oneBodyL γ w₀ (θ i) :=
    oneBody_tilt_weights γ A₀ (θ i) hγ.1 hγ.2 hbase.1 (hInterior i).1 (hInterior i).2
  have Hbound:=maximizing_weighted_slot_bound u v (fun i=>(hweights i).1) (fun i=>(hweights i).2.1)
    B₀ hbase.2.1 (fun i=> (hweights i).2.2.2.1.trans hbase.2.2.1.symm)
    x y z hx hy hz he
  have hAf:(fun i=>weightedA (u i) (v i))=(fun i=>A₀*Real.exp (θ i)):=funext (fun i=>(hweights i).2.2.1)
  rw [hAf,gradeWeighted_exp_scale] at Hbound
  have hprod:(∏ i:Fin d,dilationG (u i)) = Real.exp (∑ i:Fin d,oneBodyL γ w₀ (θ i)) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i hi
    rw [← (hweights i).2.2.2.2,Real.exp_log (dilationG_pos _)]
  rw [hprod] at Hbound
  have hConst:=fractionConstant_eq_envelope r s t hr hs ht
  change dilationG u₀^(2*n)=A₀^(4*r)*B₀^(4*s)*weightedEnvelope r s t at hConst
  let F:=maximalVolumeSq d (2*r) (2*s) (2*t)
  have hF:0<F:=pow_pos (maxVolume_pos r s t) _
  have hpos:0<F*B₀^(4*s)*A₀^(4*r):=mul_pos (mul_pos hF (pow_pos hbase.2.1 _)) (pow_pos hbase.1 _)
  change F*B₀^(4*s)*(A₀^(2*(2*r))*tiltNormSq θ x)≤_ at Hbound
  rw [show 2*(2*r)=4*r by omega] at Hbound
  change tiltNormSq θ x≤weightedEnvelope r s t/F*
    Real.exp ((∑ i:Fin d,oneBodyL γ w₀ (θ i))-(d:ℝ)*oneBodyL γ w₀ 0)
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  calc
    _ ≤ Real.exp (∑ i:Fin d,oneBodyL γ w₀ (θ i)) := by
      simpa [F,mul_assoc] using Hbound
    _ = _ := by
      rw [hbase.2.2.2.2.2.2,Real.exp_sub]
      have hexp:Real.exp ((d:ℝ)*Real.log (dilationG u₀))=dilationG u₀^(2*n):=by
        rw [show (2:ℝ)*((r:ℝ)+s+t)=((2*n:ℕ):ℝ) by unfold n; push_cast; ring]
        rw [Real.exp_nat_mul,Real.exp_log (dilationG_pos u₀)]
      rw [hexp]
      change _ = F*B₀^(4*s)*A₀^(4*r)*(weightedEnvelope r s t/F*
        (Real.exp (∑ i:Fin d,oneBodyL γ w₀ (θ i))/dilationG u₀^(2*n)))
      rw [hConst]
      field_simp [hF.ne',hbase.1.ne',hbase.2.1.ne',(weightedEnvelope_pos _ _ _).ne']
      <;> ring

end
end YangEvenCuts
