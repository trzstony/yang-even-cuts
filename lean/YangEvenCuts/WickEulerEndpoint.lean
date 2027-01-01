import YangEvenCuts.WickEulerPairing
import YangEvenCuts.WickEulerMassScale
import YangEvenCuts.WickEulerCS

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d q a j:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 800000

theorem wickEuler_endpoint_ordered (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B S₀:ℝ) (hB:(wickJ q:ℝ)≤B) (hBq:(q:ℝ)/4≤B)
    (hb:0≤b) (hb':b≤1) (hbd:b*(d:ℝ)=q) (hS:2*S₀=b*(1-b)*(d:ℝ)) (hSq:(q:ℝ)/2≤2*S₀)
    (ha:a≤2*wickJ q) (ha0:2≤a) (he:Even a)
    (Tests:Set (WickOp d)) (ξ:Reused.Fk (Fin d)) (hξ:WickTestClass q (wickJ q) (wickM q) j Tests ξ)
    (v:Form (d+d) a) (hv:‖gradeEmbed v‖=1)
    (hprev:∀ k<a,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ q) k*‖gradeEmbed w‖)
    (hmax:∀ w:Form (d+d) a,‖wickFock b (gradeEmbed w) ξ‖≤‖wickFock b (gradeEmbed v) ξ‖*‖gradeEmbed w‖)
    (hF:wickT B (wickJ q) a<‖wickFock b (gradeEmbed v) ξ‖) :
    (a:ℝ)^2*‖wickFock b (gradeEmbed v) ξ‖^2*(1-(q:ℝ)^(-(2/5:ℝ)))^2≤
      4*S₀*(1+(q:ℝ)^(-(2/5:ℝ)))*
      ((∑ t:WickLabel d,∑ s:WickLabel d,‖wickFock b (Reused.ann s (Reused.ann t (gradeEmbed v))) ξ‖^2)+
       (q:ℝ)^(-(2/5:ℝ))*(wickT B (wickJ q) (a-2))^2*(a:ℝ)) := by
  let E:ℝ:=(q:ℝ)^(-(2/5:ℝ))
  let F:ℝ:=‖wickFock b (gradeEmbed v) ξ‖
  let T:ℝ:=wickT B (wickJ q) a
  let A:=wickFock b (gradeEmbed v) ξ
  let C:=wickFock b (wickSharp (gradeEmbed v)) ξ
  let D:ℝ:= (∑ t:WickLabel d,∑ s:WickLabel d,‖wickFock b (Reused.ann s (Reused.ann t (gradeEmbed v))) ξ‖^2)+
    E*(wickT B (wickJ q) (a-2))^2*(a:ℝ)
  let L:ℝ:=(Inner.inner ℂ A (wickFock b (wickEulerSum b (gradeEmbed v)) ξ)).re+
    (Inner.inner ℂ C (wickFock b (wickEulerSum b (wickSharp (gradeEmbed v))) ξ)).re
  have hE:0≤E:=by unfold E; positivity
  have hE1:E≤1:=by
    unfold E
    calc
      _ ≤ (q:ℝ)^0:=Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤q by omega)) (by norm_num)
      _ = _:=Real.rpow_zero _
  have hB0:0<B:=by
    have hq0:0<(q:ℝ):=by positivity
    linarith
  have hT:0<T:=wickT_pos hB0 (wickStableNumeric hq hlarge).1 a
  have hFp:0<F:=hT.trans hF
  have hT2:T^2≤F^2:=pow_le_pow_left₀ hT.le hF.le 2
  have hL:(a:ℝ)*(F^2-E*T^2)≤L:=wickEuler_pairing_lower hq hlarge b B hB hBq hb hb' ha he ξ v hv hprev
  have hlower:(a:ℝ)*F^2*(1-E)≤L:=by
    apply le_trans _ hL
    have hh:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT2 hE) (show 0≤(a:ℝ) by positivity)
    nlinarith only [hh]
  have hLsq:((a:ℝ)*F^2*(1-E))^2≤L^2:=pow_le_pow_left₀ (by positivity [sub_nonneg.mpr hE1]) hlower 2
  have hCS:=wickEuler_pair_CS b ξ A C (gradeEmbed v) (wickSharp (gradeEmbed v))
  change L^2≤(wickEulerMass b A+wickEulerMass b C)*
     ((∑ t:WickLabel d,‖wickFock b (Reused.ann t (gradeEmbed v)) ξ‖^2)+
      (∑ t:WickLabel d,‖wickFock b (Reused.ann t (wickSharp (gradeEmbed v))) ξ‖^2)) at hCS
  have hder:=wickEuler_derivative_pair_bound hq hlarge b B hBq hb hb' ha ha0 he ξ v (fun k hk u=>hprev k (by omega) u)
  rw [hv,one_pow,mul_one] at hder
  have hm1:wickEulerMass b A≤2*S₀*(1+E)*F^2:=
    wickEuler_actual_mass_bound hq hlarge b S₀ hb hb' hbd hS hSq ha Tests ξ hξ v
  obtain ⟨w,hw⟩:=wickSharp_grade v
  have hwn:‖gradeEmbed w‖=1:=by rw [←hw,wickSharp_norm,hv]
  have hC:‖C‖≤F:=by
    unfold C
    rw [hw]
    simpa [hwn,F] using hmax w
  have hm2:wickEulerMass b C≤2*S₀*(1+E)*F^2:=by
    have h:=wickEuler_actual_mass_bound hq hlarge b S₀ hb hb' hbd hS hSq ha Tests ξ hξ w
    rw [←hw] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hC 2) (by positivity [show 0≤S₀ by linarith]))
  have hm:wickEulerMass b A+wickEulerMass b C≤4*S₀*(1+E)*F^2:=by nlinarith only [hm1,hm2]
  have hmass0:0≤wickEulerMass b A+wickEulerMass b C:=by unfold wickEulerMass; positivity
  have hD0:0≤D:=by unfold D; positivity
  have H:((a:ℝ)*F^2*(1-E))^2≤4*S₀*(1+E)*F^2*D:=
    hLsq.trans (hCS.trans (mul_le_mul hm hder (by positivity) (by positivity [show 0≤S₀ by linarith])))
  change (a:ℝ)^2*F^2*(1-E)^2≤4*S₀*(1+E)*D
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hFp)).mp
  calc
    _ = ((a:ℝ)*F^2*(1-E))^2:=by ring
    _ ≤ _:=by nlinarith only [H]

end
end YangEvenCuts
