import YangEvenCuts.V3OneBodyWeight
import YangEvenCuts.V3LowerWeight
import YangEvenCuts.WickPreceding
import YangEvenCuts.WickStablePhysical

namespace YangEvenCuts
section
variable {d J:ℕ}

/-- The raw coefficients of a normalized letter have norm at most 1/T_a. -/
def V3Normalized (B:ℝ) (u:WickBoundedLetter d J):Prop :=
  wickT B J u.degree*‖gradeEmbed u.coeff‖≤1

theorem v3Preceding_normalized (B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J) {a:ℕ}
    (ha:a≤2*J) (v:Form (d+d) a) (hv:‖gradeEmbed v‖≤1):
    V3Normalized B (wickPrecedingLetter B hB hJ ha v hv) := by
  unfold V3Normalized wickPrecedingLetter
  simp only
  have hT:=wickT_ge_one hB hJ ha
  rw [gradeEmbed_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤wickT B J a),←mul_assoc,mul_inv_cancel₀ (by linarith),one_mul]
  exact hv

theorem v3CrudeK_letter (b B:ℝ) {p q:ℕ} (hp:2≤p) (hpq:p≤q)
    (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hB:(q:ℝ)/4≤B)
    (hb:0≤b) (hb':b≤1) (hd:b^2*(d:ℝ)≤q)
    (u:WickBoundedLetter d (wickJ p)) (hu:V3Normalized B u)
    (x:Reused.Fk (Fin d)) (hx:FockDegreeLE (2*q) x) :
    ‖wickFock b (gradeEmbed u.coeff) x‖≤v3CrudeK p (wickJ p)*‖x‖ := by
  have h:=v3_wick_normalized_action b B hp hpq hlarge hB hb hb' hd (le_refl u.degree) u.degree_le u.coeff x hx
  unfold V3Normalized at hu
  apply h.trans
  rw [mul_assoc (v3CrudeK p (wickJ p)) (wickT B (wickJ p) u.degree)]
  calc
    _≤v3CrudeK p (wickJ p)*1*‖x‖:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by unfold v3CrudeK; positivity)) (norm_nonneg _)
    _=_:=by rw [mul_one]

theorem v3_weight_factor {p J a:ℕ} (hp:2≤p) (hJ:1≤J) (ha:a≤2*J)
    {α:ℝ} (_hα:0≤α) (hα':α≤1):
    3*v3CrudeK p J*Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt 2))≤wickStableK p J := by
  have hp0:0<(p:ℝ):=by positivity
  have hp2:2≤(p:ℝ):=by exact_mod_cast hp
  have hlog:1/2≤Real.log (p:ℝ):=by
    have h:=Real.log_le_log (by norm_num : (0:ℝ)<2) hp2
    have hg:=Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at hg
    linarith
  have hJr:1≤(J:ℝ):=by exact_mod_cast hJ
  have har:(a:ℝ)≤2*(J:ℝ):=by exact_mod_cast ha
  have hs:Real.sqrt 2≤(2:ℝ):=by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  have he:2*α*(2*(a+1:ℝ)*Real.sqrt 2)≤24*(J:ℝ):=by
    calc
      _≤2*1*(2*(a+1:ℝ)*2):=by gcongr
      _≤_:=by linarith
  have h3:3≤Real.exp 2:=by linarith [Real.add_one_le_exp (2:ℝ)]
  unfold v3CrudeK wickStableK
  calc
    _≤Real.exp 2*(p:ℝ)^(3*J)*Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt 2)):=by gcongr
    _=Real.exp (2+((3*J:ℕ):ℝ)*Real.log p+2*α*(2*(a+1:ℝ)*Real.sqrt 2)):=by
      rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_log hp0]
    _≤_:=Real.exp_le_exp.mpr (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hlog (show 0≤(J:ℝ) by positivity)])

end
section
variable {n:ℕ}
attribute [local irreducible] expGram

private theorem v3_center_weight {d:ℕ} (Q X:WickOp d) (ξ:Reused.Fk (Fin d)) (z:ℂ) (K:ℝ)
    (h:‖Q (X ξ)‖≤K*‖Q ξ‖):‖(z • Q) (X ξ)‖≤K*‖(z • Q) ξ‖:=by
  rw [LinearMap.smul_apply,LinearMap.smul_apply,norm_smul,norm_smul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg z)).trans_eq (by ring)

theorem v3PhysicalTests_letter (b B α S μ:ℝ) (w₀:Form (2*n) 2) {p q:ℕ}
    (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hB:(q:ℝ)/4≤B)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n:ℕ):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (Q:WickOp (2*n)) (hQ:Q∈wickPhysicalTests b α S μ w₀)
    (u:WickBoundedLetter (2*n) (wickJ p)) (hu:V3Normalized B u) (x:PlaneFock n)
    (hx:FockDegreeLE (2*q) x):
    ‖Q (wickFock b (gradeEmbed u.coeff) x)‖≤wickStableK p (wickJ p)*‖Q x‖ := by
  have hJ:1≤wickJ p:=(wickStableNumeric hp hlarge).1
  have hfac:=v3_weight_factor hp hJ u.degree_le hα hα'
  let a:=u.degree
  let C:=v3CrudeK p (wickJ p)
  let T:=wickT B (wickJ p) a
  have hnorm:T*‖gradeEmbed u.coeff‖≤1:=hu
  have hC:0≤C:=by unfold C v3CrudeK; positivity
  have hsmall:C*T*‖gradeEmbed u.coeff‖≤C:=by
    rw [mul_assoc]
    exact mul_le_of_le_one_right hC hnorm
  have hexp:Real.exp (α*(2*(a+1:ℝ)*Real.sqrt 2))≤Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt 2)):=by
    apply Real.exp_le_exp.mpr
    nlinarith [show 0≤α*(2*(a+1:ℝ)*Real.sqrt 2) by positivity]
  have hHfac:C*Real.exp (α*(2*(a+1:ℝ)*Real.sqrt 2))≤wickStableK p (wickJ p):=by
    apply le_trans _ hfac
    exact mul_le_mul (by linarith) hexp (by positivity) (by positivity)
  have hW (w:Form (2*n) 2) (hw:IsUnit w) (c:ℝ):
      ‖wickWTest w α c (wickFock b (gradeEmbed u.coeff) x)‖≤wickStableK p (wickJ p)*‖wickWTest w α c x‖ := by
    unfold wickWTest
    apply v3_center_weight
    have hh:=v3_wickLower_exp_weight b B hp hpq hlarge hB u.degree_le hb hb' (by exact_mod_cast hd) w hw u.coeff x hx α hα hr
    rw [show normSq w=1 from hw,mul_one] at hh
    apply hh.trans
    change 3*(C*T*‖gradeEmbed u.coeff‖)*Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt 2))*‖expGram (twoFormLower w) α x‖≤_
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by norm_num)) (by positivity)).trans hfac) (norm_nonneg _)
  rcases hQ with ⟨H,_,hH,rfl⟩|⟨w,hw,_,rfl⟩|⟨w,hw,_,rfl⟩
  · unfold wickHTest
    apply v3_center_weight
    have hh:=v3_wickOneBody_exp_weight b B hp hpq hlarge hB u.degree_le hb hb' hd H α hα u.coeff x hx
    rw [hH,mul_one] at hh
    apply hh.trans
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hsmall (by positivity)).trans hHfac) (norm_nonneg _)
  · exact hW w hw _
  · exact hW w hw _
end
end YangEvenCuts
