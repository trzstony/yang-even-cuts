import YangEvenCuts.V3StableClass
import YangEvenCuts.WickEulerPairEndpoint
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d p q a j k:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 1000000
theorem v3Euler_actual_mass_bound (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ))
    (b S₀:ℝ) (hb:0≤b) (hb':b≤1) (hbd:b*(d:ℝ)=q)
    (hS:2*S₀=b*(1-b)*(d:ℝ)) (hSq:(q:ℝ)/2≤2*S₀)
    (ha:a≤2*wickJ p) (Tests:Set (WickOp d)) (ξ:Reused.Fk (Fin d))
    (hξ:V3TestClass p q (wickJ p) (wickM p) j Tests ξ) (v:Form (d+d) a) :
    wickEulerMass b (wickFock b (gradeEmbed v) ξ) ≤
      2*S₀*(1+(p:ℝ)^(-(2/5:ℝ)))*‖wickFock b (gradeEmbed v) ξ‖^2 := by
  let W:=wickClassWidth (wickJ p) (wickM p) j
  let x:=wickFock b (gradeEmbed v) ξ
  have hupper:=wickFock_support_upper b (q+W) v ξ hξ.2.1
  have hlower:=wickFock_support_lower b (q-W) v ξ hξ.2.2.1
  have hx:∀ S:Finset (Fin d),x S≠0→|(S.card:ℝ)-b*(d:ℝ)|≤(W:ℝ)+a:=by
    intro S hne
    rw [hbd,abs_le]
    have hu:S.card≤q+W+a:=le_of_not_gt (fun h=>hne (hupper S h))
    have hl:q-W-a≤S.card:=le_of_not_gt (fun h=>hne (hlower S h))
    have hu':(S.card:ℝ)≤(q:ℝ)+W+a:=by exact_mod_cast hu
    have hl':q≤S.card+W+a:=by omega
    have hl'':(q:ℝ)≤(S.card:ℝ)+W+a:=by exact_mod_cast hl'
    constructor <;> linarith
  have h:=wickEuler_mass_band b S₀ ((W:ℝ)+a) hb hb' hS x hx
  have hnum:2*S₀+((W:ℝ)+a)≤2*S₀*(1+(p:ℝ)^(-(2/5:ℝ))):=by
    nlinarith only [(wickEuler_width_small (j:=j) hp hlarge ha).trans (wickEuler_width_relative hp hlarge S₀ (by
      have hh:(p:ℝ)≤q:=by exact_mod_cast hpq
      linarith))]
  exact h.trans (mul_le_mul_of_nonneg_right hnum (sq_nonneg _))


theorem v3Euler_endpoint_ordered (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ))
    (b B S₀:ℝ) (hB:(wickJ p:ℝ)≤B) (hBq:(q:ℝ)/4≤B)
    (hb:0≤b) (hb':b≤1) (hbd:b*(d:ℝ)=q) (hS:2*S₀=b*(1-b)*(d:ℝ)) (hSq:(q:ℝ)/2≤2*S₀)
    (ha:a≤2*wickJ p) (ha0:2≤a) (he:Even a)
    (Tests:Set (WickOp d)) (ξ:Reused.Fk (Fin d)) (hξ:V3TestClass p q (wickJ p) (wickM p) j Tests ξ)
    (v:Form (d+d) a) (hv:‖gradeEmbed v‖=1)
    (hprev:∀ k<a,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ p) k*‖gradeEmbed w‖)
    (hmax:∀ w:Form (d+d) a,‖wickFock b (gradeEmbed w) ξ‖≤‖wickFock b (gradeEmbed v) ξ‖*‖gradeEmbed w‖)
    (hF:wickT B (wickJ p) a<‖wickFock b (gradeEmbed v) ξ‖) :
    (a:ℝ)^2*‖wickFock b (gradeEmbed v) ξ‖^2*(1-(p:ℝ)^(-(2/5:ℝ)))^2≤
      4*S₀*(1+(p:ℝ)^(-(2/5:ℝ)))*
      ((∑ t:WickLabel d,∑ s:WickLabel d,‖wickFock b (Reused.ann s (Reused.ann t (gradeEmbed v))) ξ‖^2)+
       (p:ℝ)^(-(2/5:ℝ))*(wickT B (wickJ p) (a-2))^2*(a:ℝ)) := by
  let E:ℝ:=(p:ℝ)^(-(2/5:ℝ))
  let F:ℝ:=‖wickFock b (gradeEmbed v) ξ‖
  let T:ℝ:=wickT B (wickJ p) a
  let A:=wickFock b (gradeEmbed v) ξ
  let C:=wickFock b (wickSharp (gradeEmbed v)) ξ
  let D:ℝ:= (∑ t:WickLabel d,∑ s:WickLabel d,‖wickFock b (Reused.ann s (Reused.ann t (gradeEmbed v))) ξ‖^2)+
    E*(wickT B (wickJ p) (a-2))^2*(a:ℝ)
  let L:ℝ:=(Inner.inner ℂ A (wickFock b (wickEulerSum b (gradeEmbed v)) ξ)).re+
    (Inner.inner ℂ C (wickFock b (wickEulerSum b (wickSharp (gradeEmbed v))) ξ)).re
  have hE:0≤E:=by unfold E; positivity
  have hE1:E≤1:=by
    unfold E
    calc
      _ ≤ (p:ℝ)^0:=Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤p by omega)) (by norm_num)
      _ = _:=Real.rpow_zero _
  have hB0:0<B:=by
    have hq0:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    linarith
  have hT:0<T:=wickT_pos hB0 (wickStableNumeric hp hlarge).1 a
  have hFp:0<F:=hT.trans hF
  have hT2:T^2≤F^2:=pow_le_pow_left₀ hT.le hF.le 2
  have hL:(a:ℝ)*(F^2-E*T^2)≤L:=wickEuler_pairing_lower hp hlarge b B hB (by
    have hh:(p:ℝ)≤q:=by exact_mod_cast hpq
    linarith) hb hb' ha he ξ v hv hprev
  have hlower:(a:ℝ)*F^2*(1-E)≤L:=by
    apply le_trans _ hL
    have hh:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT2 hE) (show 0≤(a:ℝ) by positivity)
    nlinarith only [hh]
  have hLsq:((a:ℝ)*F^2*(1-E))^2≤L^2:=pow_le_pow_left₀ (by positivity [sub_nonneg.mpr hE1]) hlower 2
  have hCS:=wickEuler_pair_CS b ξ A C (gradeEmbed v) (wickSharp (gradeEmbed v))
  change L^2≤(wickEulerMass b A+wickEulerMass b C)*
     ((∑ t:WickLabel d,‖wickFock b (Reused.ann t (gradeEmbed v)) ξ‖^2)+
      (∑ t:WickLabel d,‖wickFock b (Reused.ann t (wickSharp (gradeEmbed v))) ξ‖^2)) at hCS
  have hder:=wickEuler_derivative_pair_bound hp hlarge b B (by
    have hh:(p:ℝ)≤q:=by exact_mod_cast hpq
    linarith) hb hb' ha ha0 he ξ v (fun k hk u=>hprev k (by omega) u)
  rw [hv,one_pow,mul_one] at hder
  have hm1:wickEulerMass b A≤2*S₀*(1+E)*F^2:=
    v3Euler_actual_mass_bound hp hpq hlarge b S₀ hb hb' hbd hS hSq ha Tests ξ hξ v
  obtain ⟨w,hw⟩:=wickSharp_grade v
  have hwn:‖gradeEmbed w‖=1:=by rw [←hw,wickSharp_norm,hv]
  have hC:‖C‖≤F:=by
    unfold C
    rw [hw]
    simpa [hwn,F] using hmax w
  have hm2:wickEulerMass b C≤2*S₀*(1+E)*F^2:=by
    have h:=v3Euler_actual_mass_bound hp hpq hlarge b S₀ hb hb' hbd hS hSq ha Tests ξ hξ w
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


theorem v3Euler_endpoint_pairs (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ))
    (b B S₀:ℝ) (hB:(wickJ p:ℝ)≤B) (hBq:(q:ℝ)/4≤B)
    (hb:0≤b) (hb':b≤1) (hbd:b*(d:ℝ)=q) (hS:2*S₀=b*(1-b)*(d:ℝ)) (hSq:(q:ℝ)/2≤2*S₀)
    (ha:2+k≤2*wickJ p) (he:Even (2+k))
    (Tests:Set (WickOp d)) (ξ:Reused.Fk (Fin d)) (hξ:V3TestClass p q (wickJ p) (wickM p) j Tests ξ)
    (v:Form (d+d) (2+k)) (hv:‖gradeEmbed v‖=1)
    (hprev:∀ a<2+k,∀ w:Form (d+d) a,‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ p) a*‖gradeEmbed w‖)
    (hmax:∀ w:Form (d+d) (2+k),‖wickFock b (gradeEmbed w) ξ‖≤‖wickFock b (gradeEmbed v) ξ‖*‖gradeEmbed w‖)
    (hF:wickT B (wickJ p) (2+k)<‖wickFock b (gradeEmbed v) ξ‖) :
    (((2+k:ℕ):ℝ)/2)^2*‖wickFock b (gradeEmbed v) ξ‖^2*(1-(p:ℝ)^(-(2/5:ℝ)))^2≤
      2*S₀*(1+(p:ℝ)^(-(2/5:ℝ)))*
      ((∑ I:DetIndex (d+d) 2,‖wickFock b (gradeEmbed (partialContract v I)) ξ‖^2)+
       (p:ℝ)^(-(2/5:ℝ))*(wickT B (wickJ p) k)^2*(((2+k:ℕ):ℝ)/2)) := by
  have h:=v3Euler_endpoint_ordered hp hpq hlarge b B S₀ hB hBq hb hb' hbd hS hSq ha (by omega) he Tests ξ hξ v hv hprev hmax hF
  rw [wickDoubleAnn_pair b ξ v,show 2+k-2=k by omega] at h
  nlinarith only [h]


end
end YangEvenCuts
