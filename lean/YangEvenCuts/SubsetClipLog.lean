import YangEvenCuts.TransportCharacterBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 600000

noncomputable def subsetClip (x:ℝ):ℝ:=max (1/2) (min 2 x)

theorem subsetClip_bounds (x:ℝ):1/2≤subsetClip x ∧ subsetClip x≤2:=by
  unfold subsetClip
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem subsetClip_id (x:ℝ) (h:1/2≤x ∧ x≤2):subsetClip x=x:=by unfold subsetClip; rw [min_eq_right h.2,max_eq_right h.1]

theorem subsetClip_lip (x y:ℝ):|subsetClip x-subsetClip y|≤|x-y|:=by
  unfold subsetClip
  simp only [max_def,min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x-y),neg_abs_le (x-y)]

theorem subsetLog_lip (x y:ℝ) (hx:1/2≤x) (hy:1/2≤y):|Real.log x-Real.log y|≤2*|x-y|:=by
  have hx0:0<x:=by linarith
  have hy0:0<y:=by linarith
  have H (a b:ℝ) (ha:1/2≤a) (hb:1/2≤b) (hab:a≤b):
      Real.log b-Real.log a≤2*(b-a):=by
    have ha0:0<a:=by linarith
    have hb0:0<b:=by linarith
    rw [←Real.log_div hb0.ne' ha0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hb0 ha0)).trans ?_
    rw [div_sub_one ha0.ne']
    exact (div_le_iff₀ ha0).mpr (by nlinarith [mul_nonneg (show 0≤b-a by linarith) (show 0≤2*a-1 by linarith)])
  by_cases h:x≤y
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx0 h)),abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [H x y hx hy h]
  · have h':y≤x:=le_of_not_ge h
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy0 h')),abs_of_nonneg (sub_nonneg.mpr h')]
    exact H y x hy hx h'

theorem subsetExpPhase_lip (a b:ℝ):
    ‖Complex.exp (Complex.I*(a:ℂ))-Complex.exp (Complex.I*(b:ℂ))‖≤|a-b|:=by
  have he:Complex.exp (Complex.I*(a:ℂ))-Complex.exp (Complex.I*(b:ℂ))=
      Complex.exp (Complex.I*(b:ℂ))*(Complex.exp (Complex.I*((a-b:ℝ):ℂ))-1):=by
    rw [mul_sub,←Complex.exp_add,mul_one]
    congr 1
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_exp]
  have h: (Complex.I*(b:ℂ)).re=0:=by simp
  rw [h,Real.exp_zero,one_mul]
  simpa only [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=a-b))

noncomputable def subsetClipPhase (u x:ℝ):ℂ:=Complex.exp (Complex.I*((-u*Real.log (subsetClip x)/2:ℝ):ℂ))

theorem subsetClipPhase_norm (u x:ℝ):‖subsetClipPhase u x‖=1:=by unfold subsetClipPhase; rw [Complex.norm_exp]; simp

theorem subsetClipPhase_lip (u x y:ℝ):
    ‖subsetClipPhase u x-subsetClipPhase u y‖≤|u| *|x-y|:=by
  unfold subsetClipPhase
  apply (subsetExpPhase_lip _ _).trans
  rw [show -u*Real.log (subsetClip x)/2-(-u*Real.log (subsetClip y)/2)=(-u/2)*(Real.log (subsetClip x)-Real.log (subsetClip y)) by ring,abs_mul,abs_div,abs_neg,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  have H:=subsetLog_lip (subsetClip x) (subsetClip y) (subsetClip_bounds x).1 (subsetClip_bounds y).1
  have H2:=H.trans (mul_le_mul_of_nonneg_left (subsetClip_lip x y) (by norm_num))
  exact (mul_le_mul_of_nonneg_left H2 (by positivity :0≤|u| / 2)).trans_eq (by ring)

end YangEvenCuts
