import YangEvenCuts.StartingReturnPolynomial
import YangEvenCuts.StartingNumeric

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace Topology
open Filter

theorem startingReturn_le_norm {d p:ℕ} (hp:p≤d) (f:Form d p) (q:ℝ)
    (hq:0≤q) (hq1:q≤1) : startingReturn f q≤(normSq f)^2 := by
  by_cases he:q=1
  · rw [he,startingReturn_one]
  have hu:0≤Real.sqrt q:=Real.sqrt_nonneg _
  have hu1:Real.sqrt q<1:=by rw [Real.sqrt_lt' (by norm_num)]; simpa using lt_of_le_of_ne hq1 he
  have h:=physicalStartingState_returnPoly hp f (Real.sqrt q) hu hu1
  rw [Real.sq_sqrt hq] at h
  rw [← h,physicalStartingState_norm hp,physicalRotationWeighted_return]
  let X:=tensorVec (gradeEmbed f) (gradeEmbed f)
  have hnorm:=norm_inner_le_norm (𝕜:=ℂ) X (exchangeRotationWeighted (fun _=>startingRatio (Real.sqrt q)) Finset.univ X)
  rw [exchangeRotationWeighted_norm,← pow_two,tensorVec_norm_sq,gradeEmbed_norm] at hnorm
  exact (Complex.re_le_norm _).trans (by simpa [pow_two] using hnorm)

theorem startingMax_endpoint {r s t:ℕ} (hr:0<r) (hs:0<s) (ht:0<t)
    (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s))
    (z:HilbertForm (2*(r+s+t)) (2*t)) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=
      (maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ)) :
    let ν:=startNu (2*r) (2*s) (2*t)
    let F:=maximalVolumeSq (2*(r+s+t)) (2*r) (2*s) (2*t)
    (F/weightedEnvelope r s t)^2≤startingReturn (WithLp.ofLp y) (min ν (1-ν)) := by
  let n:=r+s+t
  let a:=slotFraction n r
  let b:=slotFraction n s
  let c:=slotFraction n t
  let F:=maximalVolumeSq (2*n) (2*r) (2*s) (2*t)
  let W:=weightedEnvelope r s t
  let ν:=startNu (2*r) (2*s) (2*t)
  have hn:0<n:=by unfold n; omega
  have ha:=slotFraction_pos n r hr hn
  have hb:=slotFraction_pos n s hs hn
  have hc:=slotFraction_pos n t ht hn
  have habc:a+b+c=1:=slotFraction_sum r s t hn
  let L:=fun u:ℝ=>(F/W)^2*startingReturn (WithLp.ofLp z) (u^2)
  let R:=fun u:ℝ=>startingReturn (WithLp.ofLp y) ((startingAngleParameter b c u)^2)
  have hL:Continuous L:=continuous_const.mul ((startingReturn_continuous _).comp (continuous_id.pow 2))
  have hR:Continuous R:=by
    apply (startingReturn_continuous _).comp
    unfold startingAngleParameter
    fun_prop
  have hunitx:normSq (WithLp.ofLp x)=1:=by rw [← hilbertForm_normSq,hx,one_pow]
  have hunitz:normSq (WithLp.ofLp z)=1:=by rw [← hilbertForm_normSq,hz,one_pow]
  have hineq (u:ℝ) (hum:u∈Set.Ico (0:ℝ) 1) : L u≤R u := by
    have h₁:=startingAngleParameter_lt_one a b c u ha hb hc habc hum.1 hum.2
    have h₂:=startingAngleParameter_lt_one b a c u hb ha hc (by linarith) hum.1 hum.2
    have hh:=startingMax_product hr hs ht x y z hx hy hz he u hum.1 hum.2
    dsimp only at hh
    rw [physicalStartingState_returnPoly (by omega : 2*t≤2*n) (WithLp.ofLp z) _ hum.1 hum.2,
      physicalStartingState_returnPoly (by omega : 2*r≤2*n) (WithLp.ofLp x) _ h₁.1 h₁.2,
      physicalStartingState_returnPoly (by omega : 2*s≤2*n) (WithLp.ofLp y) _ h₂.1 h₂.2] at hh
    have hX:=startingReturn_le_norm (by omega : 2*r≤2*n) (WithLp.ofLp x)
      ((startingAngleParameter a c u)^2) (sq_nonneg _) (by nlinarith [h₁.1,h₁.2])
    rw [hunitx,one_pow] at hX
    have hY:0≤R u:=by
      change 0≤startingReturn (WithLp.ofLp y) ((startingAngleParameter b c u)^2)
      rw [← physicalStartingState_returnPoly (by omega : 2*s≤2*n) (WithLp.ofLp y) _ h₂.1 h₂.2]
      exact sq_nonneg _
    exact hh.trans (by simpa [R] using mul_le_mul_of_nonneg_right hX hY)
  letI : NeBot (𝓝[Set.Ico (0:ℝ) 1] (1:ℝ)):=right_nhdsWithin_Ico_neBot (by norm_num)
  have hlimit:L 1≤R 1:=le_of_tendsto_of_tendsto hL.continuousAt.continuousWithinAt hR.continuousAt.continuousWithinAt
    (by filter_upwards [self_mem_nhdsWithin] with u hu; exact hineq u hu) 
  -- replace event with membership in filter
  dsimp [L,R] at hlimit
  rw [one_pow,startingReturn_one,hunitz,one_pow,mul_one,startingAngle_at_one_eq_nu r s t hr hs ht] at hlimit
  change (F/W)^2≤startingReturn (WithLp.ofLp y) (min ν (1-ν))
  by_cases hν:ν≤1-ν
  · rw [min_eq_left hν]; exact hlimit
  · rw [min_eq_right (le_of_not_ge hν),← startingReturn_symm]; exact hlimit

end YangEvenCuts
