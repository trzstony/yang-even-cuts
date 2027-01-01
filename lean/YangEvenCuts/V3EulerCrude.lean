import YangEvenCuts.WickEulerMass
import YangEvenCuts.WickEulerCS

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d a:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 800000

theorem v3_euler_mass_upper (b q:ℝ) (hb:0≤b) (hb':b≤1)
    (hd:b^2*(d:ℝ)≤q) (N:ℕ) (hN:(N:ℝ)≤3*q)
    (x:Reused.Fk (Fin d)) (hx:FockDegreeLE N x) :
    wickEulerMass b x≤4*q*‖x‖^2 := by
  rw [wickEuler_mass_exact,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases hz:x S=0
  · simp [hz]
  · have hcard:S.card≤N:=by by_contra! h; exact hz (hx S h)
    have hcr:(S.card:ℝ)≤N:=by exact_mod_cast hcard
    have hcoef:(1-b)^2≤1:=by nlinarith
    have h1:(1-b)^2*(S.card:ℝ)≤3*q := by
      calc
        _≤1*(S.card:ℝ):=mul_le_mul_of_nonneg_right hcoef (by positivity)
        _≤_:=by linarith
    have h2:b^2*((d:ℝ)-S.card)≤q:=by
      calc
        _≤b^2*(d:ℝ):=mul_le_mul_of_nonneg_left (by linarith [show (0:ℝ)≤S.card by positivity] : (d:ℝ)-S.card≤d) (sq_nonneg _)
        _≤_:=hd
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

noncomputable def v3EulerInv (b:ℝ) (v:Form (d+d) a):Form (d+d) a :=
  fun I => if (a:ℝ)/2≤wickEulerEigen b I.val then
    ((wickEulerEigen b I.val:ℝ):ℂ)⁻¹*v I else 0

noncomputable def v3EulerHigh (b:ℝ) (v:Form (d+d) a):Form (d+d) a :=
  fun I => if (a:ℝ)/2≤wickEulerEigen b I.val then v I else 0

theorem v3EulerInv_embed (b:ℝ) (ha:0<a) (v:Form (d+d) a):
    wickEulerSum b (gradeEmbed (v3EulerInv b v))=gradeEmbed (v3EulerHigh b v) := by
  rw [←wickEulerForm_embed]
  congr 1
  funext I
  unfold wickEulerForm v3EulerInv v3EulerHigh
  split_ifs with hi
  · have hp:0<wickEulerEigen b I.val:=by
      have h:(0:ℝ)<a:=by exact_mod_cast ha
      linarith
    rw [←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),one_mul]
  · simp

theorem v3EulerInv_norm (b:ℝ) (ha:0<a) (v:Form (d+d) a):
    ‖gradeEmbed (v3EulerInv b v)‖≤(2/(a:ℝ))*‖gradeEmbed v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  rw [gradeEmbed_at,gradeEmbed_at]
  split_ifs with hS
  · unfold v3EulerInv
    split_ifs with hi
    · have hp:0<wickEulerEigen b S:=by
        have h:(0:ℝ)<a:=by positivity
        linarith
      rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.le,mul_pow]
      gcongr
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ hp (by positivity : (0:ℝ)<a)).mpr
      linarith
    · simp
      positivity
  · simp

theorem v3EulerHigh_norm (b:ℝ) (v:Form (d+d) a):
    ‖gradeEmbed (v3EulerHigh b v)‖≤‖gradeEmbed v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro S _
  rw [gradeEmbed_at,gradeEmbed_at]
  split_ifs with hS
  · unfold v3EulerHigh; split_ifs <;> simp
  · simp

theorem v3EulerHigh_bound (b q:ℝ) (hb:0≤b) (hb':b≤1)
    (hd:b^2*(d:ℝ)≤q) (ha:0<a) (N n:ℕ) (hN:(N:ℝ)≤3*q) (hn:n+a≤N)
    (v:Form (d+d) a) (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE n ξ)
    (A:ℝ) (hA:0≤A)
    (hp:∀ w:Form (d+d) (a-1),‖wickFock b (gradeEmbed w) ξ‖≤A*‖gradeEmbed w‖) :
    ‖wickFock b (gradeEmbed (v3EulerHigh b v)) ξ‖≤4*Real.sqrt (q/(a:ℝ))*A*‖gradeEmbed v‖ := by
  let u:=v3EulerInv b v
  let x:=wickFock b (gradeEmbed (v3EulerHigh b v)) ξ
  have hx:FockDegreeLE N x:=FockDegreeLE_mono _ hn (wickFock_support_upper b n _ ξ hξ)
  have hm:=v3_euler_mass_upper b q hb hb' hd N hN x hx
  have hcs:=wickEuler_pair_CS b ξ x 0 (gradeEmbed u) 0
  rw [show wickEulerSum b (gradeEmbed u)=gradeEmbed (v3EulerHigh b v) from v3EulerInv_embed b ha v] at hcs
  simp only [inner_zero_left,Complex.zero_re,add_zero,map_zero,LinearMap.zero_apply,norm_zero,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero] at hcs
  change ((Inner.inner ℂ x x).re)^2≤wickEulerMass b x*(∑ t:WickLabel d,‖wickFock b (Reused.ann t (gradeEmbed u)) ξ‖^2) at hcs
  rw [show (Inner.inner ℂ x x).re=‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) x] at hcs
  have hd' : (∑ t:WickLabel d,‖wickFock b (Reused.ann t (gradeEmbed u)) ξ‖^2)≤A^2*(a:ℝ)*‖gradeEmbed u‖^2 := by
    calc
      _≤∑ t:WickLabel d,A^2*‖Reused.ann t (gradeEmbed u)‖^2:=by
        apply Finset.sum_le_sum
        intro t _
        obtain ⟨w,hw⟩:=wickAnn_grade_pred u ha t
        rw [hw,←mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hp w) 2
      _=_:=by rw [←Finset.mul_sum,wickAnn_sum_sq u ha]; ring
  have hup:=v3EulerInv_norm b ha v
  have hq0:0≤q:=(by positivity : 0≤b^2*(d:ℝ)).trans hd
  have htot: (‖x‖^2)^2≤(4*q*‖x‖^2)*(A^2*(a:ℝ)*((2/(a:ℝ))*‖gradeEmbed v‖)^2) := by
    apply hcs.trans
    apply mul_le_mul hm
    · exact hd'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hup 2) (by positivity))
    · positivity
    · positivity
  change ‖x‖≤_
  by_cases hz:‖x‖=0
  · rw [hz]; positivity
  have hxs:0<‖x‖^2:=sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  apply le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_of_pos_right hxs).mp
  calc
    ‖x‖^2*‖x‖^2=(‖x‖^2)^2:=by ring
    _≤_:=htot
    _=(4*Real.sqrt (q/(a:ℝ))*A*‖gradeEmbed v‖)^2*‖x‖^2:=by
      simp only [mul_pow,Real.sq_sqrt (by positivity : 0≤q/(a:ℝ))]
      field_simp
      ; ring


noncomputable def v3EulerLow (b:ℝ) (v:Form (d+d) a):Form (d+d) a :=
  fun I => if (a:ℝ)/2≤wickEulerEigen b I.val then 0 else v I

theorem v3Euler_split (b:ℝ) (v:Form (d+d) a):
    v=v3EulerHigh b v+v3EulerLow b v := by
  funext I
  change v I=(v3EulerHigh b v) I+(v3EulerLow b v) I
  unfold v3EulerHigh v3EulerLow
  split_ifs <;> simp

theorem v3EulerLow_norm (b:ℝ) (v:Form (d+d) a):
    ‖gradeEmbed (v3EulerLow b v)‖≤‖gradeEmbed v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro S _
  rw [gradeEmbed_at,gradeEmbed_at]
  split_ifs with hS
  · unfold v3EulerLow; split_ifs <;> simp
  · simp

theorem v3EulerLow_sharp_high (b:ℝ) (v:Form (d+d) a):
    ∃ w:Form (d+d) a,wickSharp (gradeEmbed (v3EulerLow b v))=gradeEmbed w ∧
      v3EulerHigh b w=w ∧ ‖gradeEmbed w‖≤‖gradeEmbed v‖ := by
  obtain ⟨w,hw⟩:=wickSharp_grade (v3EulerLow b v)
  refine ⟨w,hw,?_,?_⟩
  · funext I
    unfold v3EulerHigh
    split_ifs with hi
    · rfl
    · let S:Finset (WickLabel d):=(wickPartnerSet d).symm I.val
      have hS:wickPartnerSet d S=I.val:=(wickPartnerSet d).apply_symm_apply _
      have hc:S.card=a:=by
        have he:(wickPartnerSet d S).card=S.card:=Finset.card_map _
        rw [hS,I.property] at he
        omega
      have he:=wickEulerEigen_partner b S
      rw [hS,hc] at he
      have hL:(a:ℝ)/2≤wickEulerEigen b S:=by linarith
      have h:=wickSharp_coord (gradeEmbed (v3EulerLow b v)) S
      rw [hw,hS,gradeEmbed_at,dite_eq_left I.property,gradeEmbed_at,dite_eq_left hc] at h
      rw [v3EulerLow,ite_eq_left hL,star_zero,zero_mul] at h
      exact h.symm
  · rw [←hw,wickSharp_norm]
    exact v3EulerLow_norm b v

/-- Even cutoff recurrence with a spare band of a degrees. Unlike the
paper's projection proof, this bounds the low block by duality on the
actual output and permits a larger band for lower-degree induction. -/
theorem v3Euler_even_recurrence (b q:ℝ) (hb:0≤b) (hb':b≤1)
    (hd:b^2*(d:ℝ)≤q) (ha:0<a) (N n:ℕ) (hN:(N:ℝ)≤3*q) (hn:n+2*a≤N)
    (v:Form (d+d) a) (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE n ξ)
    (A:ℝ) (hA:0≤A)
    (hp:∀ x:Reused.Fk (Fin d),FockDegreeLE (n+a) x→∀ w:Form (d+d) (a-1),
      ‖wickFock b (gradeEmbed w) x‖≤A*‖gradeEmbed w‖*‖x‖) :
    ‖wickFock b (gradeEmbed v) ξ‖≤8*Real.sqrt (q/(a:ℝ))*A*‖gradeEmbed v‖*‖ξ‖ := by
  let u:=v3EulerLow b v
  let x:=wickFock b (gradeEmbed u) ξ
  obtain ⟨w,hw,hhw,hnw⟩:=v3EulerLow_sharp_high b v
  have hx:FockDegreeLE (n+a) x:=wickFock_support_upper b n u ξ hξ
  have hl:=v3EulerHigh_bound b q hb hb' hd ha N (n+a) hN (by omega) w x hx
    (A*‖x‖) (by positivity) (fun f=>by rw [mul_right_comm]; exact hp x hx f)
  rw [hhw,←hw,wickSharp_map,hw] at hl
  have hlow:‖x‖≤4*Real.sqrt (q/(a:ℝ))*A*‖gradeEmbed v‖*‖ξ‖:=by
    by_cases hz:‖x‖=0
    · rw [hz]; positivity
    have hxp:0<‖x‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have he:‖x‖^2≤‖star (wickFock b (gradeEmbed u)) x‖*‖ξ‖ := by
      have h:=norm_inner_le_norm (𝕜:=ℂ) (star (wickFock b (gradeEmbed u)) x) ξ
      rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left,show wickFock b (gradeEmbed u) ξ=x from rfl,inner_self_eq_norm_sq_to_K,norm_pow] at h
      simpa [LinearMap.star_eq_adjoint] using h
    apply (mul_le_mul_iff_of_pos_right hxp).mp
    calc
      _=‖x‖^2:=by ring
      _≤_:=he
      _≤(4*Real.sqrt (q/(a:ℝ))*(A*‖x‖)*‖gradeEmbed w‖)*‖ξ‖:=mul_le_mul_of_nonneg_right hl (norm_nonneg _)
      _≤(4*Real.sqrt (q/(a:ℝ))*(A*‖x‖)*‖gradeEmbed v‖)*‖ξ‖:=by gcongr
      _=_:=by ring
  have hhi:=v3EulerHigh_bound b q hb hb' hd ha N n hN (by omega) v ξ hξ
    (A*‖ξ‖) (by positivity) (fun f=>by rw [mul_right_comm]; exact hp ξ (FockDegreeLE_mono _ (by omega) hξ) f)
  calc
    _=‖wickFock b (gradeEmbed (v3EulerHigh b v)) ξ+x‖:=by
      conv_lhs => rw [v3Euler_split b v,gradeEmbed_add,map_add,LinearMap.add_apply]
    _≤_:=norm_add_le _ _
    _≤_:=by have :=add_le_add hhi hlow; linarith
end
end YangEvenCuts
