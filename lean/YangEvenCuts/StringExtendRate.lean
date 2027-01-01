import YangEvenCuts.StringExtendWedge
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000

theorem string_log_near (P η:ℝ) (hη:0≤η) (hη1:η≤1/2) (hP:1-η≤P) (hP1:P≤1):
    0≤-Real.log P∧-Real.log P≤2*η:=by
  have hP0:0<P:=by linarith
  have H:=Real.log_le_sub_one_of_pos (inv_pos.mpr hP0)
  rw [Real.log_inv] at H
  have HH:P⁻¹-1=(1-P)/P:=by field_simp <;> ring
  rw [HH] at H
  have H':(1-P)/P≤2*η:=by
    apply (div_le_iff₀ hP0).mpr
    have H1:=mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤P by linarith) (show 0≤2*η by positivity)
    linarith
  exact ⟨neg_nonneg.mpr (Real.log_nonpos hP0.le hP1),H.trans H'⟩

theorem string_extension_error (s r K:ℕ) (hr:0<r) (hs:0<s) (hsmall:((r+K*r+1:ℕ):ℝ)*8/(s:ℝ)≤1)
    (P η:ℝ) (hη:0≤η) (hη1:η≤1/2) (hP:1-η≤P) (hP1:P≤1):
    let E:=((r+K*r:ℕ):ℝ)*(1+8/(s:ℝ))^(r+K*r+1)*(-Real.log P/(r:ℝ))
    0≤E∧E≤2*Real.exp 1*((K:ℝ)+1)*η:=by
  let E:=((r+K*r:ℕ):ℝ)*(1+8/(s:ℝ))^(r+K*r+1)*(-Real.log P/(r:ℝ))
  obtain ⟨H1,H2⟩:=string_log_near P η hη hη1 hP hP1
  have hr0:0<(r:ℝ):=by exact_mod_cast hr
  have hs0:0<(s:ℝ):=by exact_mod_cast hs
  have H:=string_loss_growth_exp (r+K*r+1) (s:ℝ) 8 hs0 (by norm_num)
  have HH:=H.trans (Real.exp_le_exp.mpr hsmall)
  have HE1:0≤E:=by unfold E; positivity
  have HE2:E≤((r+K*r:ℕ):ℝ)*Real.exp 1*(2*η/(r:ℝ)):=by
    unfold E
    exact mul_le_mul (mul_le_mul_of_nonneg_left HH (by positivity)) (div_le_div_of_nonneg_right H2 hr0.le) (by positivity) (by positivity)
  refine ⟨HE1,HE2.trans_eq ?_⟩
  push_cast
  field_simp
  <;> ring

variable {n:ℕ}
/-- A version of the physical extension lemma with error linear in η before
taking square roots and with the interval length K r explicit. -/
theorem stringExtend_short (v:Form (2*n) 2) (hv:IsUnit v)
    (s r K:ℕ) (hr:0<r) (hs:4≤s) (hq:K*r≤s)
    (hfloor:(s:ℝ)/2≤((s-K*r:ℕ):ℝ))
    (hceil:(s:ℝ)/2≤(n:ℝ)-((s+r+K*r:ℕ):ℝ))
    (hsmall:((r+K*r+1:ℕ):ℝ)*8/(s:ℝ)≤1)
    (y z:PlaneFock n) (hy:y∈stringGrade n s) (hy1:‖y‖=1) (hz1:‖z‖=1)
    (η:ℝ) (hη:0≤η) (hη1:η≤1/2)
    (hTn:1-η≤‖stringMap v s r y‖^2)
    (hTz:1-η≤‖Inner.inner ℂ z (stringMap v s r y)‖)
    (hηsmall:(2*Real.exp 1*((K:ℝ)+1)+1)*η<1)
    (hqpower:0<normSq (twoPower v (K*r))):
    let L:=2*Real.exp 1*((K:ℝ)+1)*η
    (∃ y':PlaneFock n,y'∈stringGrade n (s-K*r)∧‖y'‖=1∧
      ‖stringNormalizedWedge v (s-K*r) (K*r) y'-y‖≤Real.sqrt (2*L)+Real.sqrt (2*η)+|1/stringC v (K*r)-1|)∧
    (∃ z':PlaneFock n,z'∈stringGrade n (s+r+K*r)∧‖z'‖=1∧
      ‖star (stringNormalizedWedge v (s+r) (K*r)) z'-z‖≤Real.sqrt (2*(L+η))+Real.sqrt (2*η)+|1/stringC v (K*r)-1|):=by
  let E:=((r+K*r:ℕ):ℝ)*(1+8/(s:ℝ))^(r+K*r+1)*(-Real.log (‖stringMap v s r y‖^2)/(r:ℝ))
  let L:=2*Real.exp 1*((K:ℝ)+1)*η
  have hn:s+r≤n:=by
    have H:((s+r+K*r:ℕ):ℝ)≤n:=by linarith [show 0≤(s:ℝ) by positivity]
    have H':s+r+K*r≤n:=by exact_mod_cast H
    omega
  have hT:=stringMap_contraction v hv s r hn y hy
  rw [hy1] at hT
  have hT1:‖stringMap v s r y‖^2≤1:=by nlinarith [norm_nonneg (stringMap v s r y)]
  obtain ⟨hE0,hEL⟩:=string_extension_error s r K hr (by omega) hsmall _ η hη hη1 hTn hT1
  change 0≤E at hE0
  change E≤L at hEL
  have hE1:E+η<1:=by unfold L at hEL; nlinarith only [hEL,hηsmall]
  obtain ⟨⟨y',hy',hy'1,hny⟩,⟨z',hz',hz'1,hnz⟩⟩:=stringExtend_wedge v hv s r (K*r) hr hs hq hfloor hceil y z hy hy1 hz1 η hη (by linarith) hTn hTz E rfl hE1 hqpower
  refine ⟨⟨y',hy',hy'1,hny.trans ?_⟩,⟨z',hz',hz'1,hnz.trans ?_⟩⟩
  · gcongr
  · gcongr

end YangEvenCuts
