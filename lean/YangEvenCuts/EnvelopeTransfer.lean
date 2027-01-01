import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact entropy envelope, continuous also at a zero degree,
and its supporting tangent under an ordered transfer. -/
namespace YangEvenCuts
open Set

noncomputable def xlogx (x:ℝ) : ℝ := x*Real.log x

noncomputable def logEnvelope (A B C:ℝ) : ℝ :=
  xlogx (A+B)+xlogx (A+C)+xlogx (B+C)-xlogx A-xlogx B-xlogx C-xlogx (A+B+C)

noncomputable def weightedEnvelope (A B C:ℝ) : ℝ := Real.exp (logEnvelope A B C)

theorem weightedEnvelope_pos (A B C:ℝ) : 0<weightedEnvelope A B C := Real.exp_pos _

theorem logEnvelope_swap12 (A B C:ℝ) : logEnvelope A B C=logEnvelope B A C := by
  unfold logEnvelope
  rw [add_comm B A]; ring

theorem logEnvelope_swap23 (A B C:ℝ) : logEnvelope A B C=logEnvelope A C B := by
  unfold logEnvelope
  rw [add_comm C B,show A+C+B=A+B+C by ring]; ring

theorem weightedEnvelope_zero (A B:ℝ) : weightedEnvelope A B 0=1 := by
  unfold weightedEnvelope logEnvelope xlogx
  simp
  ring_nf

noncomputable def gapLog (C q:ℝ) : ℝ := Real.log (q+C)-Real.log q

theorem gapLog_antitone (C:ℝ) (hC:0≤C) {q p:ℝ} (hq:0<q) (hqp:q≤p) :
    gapLog C p≤gapLog C q := by
  have hp : 0<p := hq.trans_le hqp
  unfold gapLog
  rw [← Real.log_div (by positivity : p+C≠0) hp.ne',
    ← Real.log_div (by positivity : q+C≠0) hq.ne']
  apply Real.log_le_log (by positivity)
  have h := div_le_div_of_nonneg_left hC hq hqp
  rw [show (p+C)/p=1+C/p by field_simp,show (q+C)/q=1+C/q by field_simp]
  linarith

noncomputable def transferLog (A B C h:ℝ) := logEnvelope (A+h) (B-h) C

theorem transferLog_eq (A B C h:ℝ) :
    transferLog A B C h = xlogx (A+B)-xlogx C-xlogx (A+B+C)+
      (xlogx (A+h+C)-xlogx (A+h))+(xlogx (B-h+C)-xlogx (B-h)) := by
  unfold transferLog logEnvelope
  rw [show A+h+(B-h)=A+B by ring]
  ring

theorem continuous_transferLog (A B C:ℝ) : Continuous (transferLog A B C) := by
  have hc : Continuous xlogx := Real.continuous_mul_log
  have he : transferLog A B C=fun h => xlogx (A+B)-xlogx C-xlogx (A+B+C)+
      (xlogx (A+h+C)-xlogx (A+h))+(xlogx (B-h+C)-xlogx (B-h)) := by
    funext h; exact transferLog_eq A B C h
  rw [he]
  exact (continuous_const.add ((hc.comp ((continuous_const.add continuous_id).add continuous_const)).sub
    (hc.comp (continuous_const.add continuous_id)))).add
    ((hc.comp ((continuous_const.sub continuous_id).add continuous_const)).sub
      (hc.comp (continuous_const.sub continuous_id)))

theorem transferLog_hasDerivAt (A B C h:ℝ) (ha:0<A+h) (hb:0<B-h) (hc:0≤C) :
    HasDerivAt (transferLog A B C) (gapLog C (A+h)-gapLog C (B-h)) h := by
  have he : transferLog A B C=fun h => xlogx (A+B)-xlogx C-xlogx (A+B+C)+
      (xlogx (A+h+C)-xlogx (A+h))+(xlogx (B-h+C)-xlogx (B-h)) := by
    funext h; exact transferLog_eq A B C h
  have h₁ : HasDerivAt (fun h:ℝ => A+h+C) 1 h := by
    simpa using (((hasDerivAt_id h).const_add A).add_const C)
  have h₂ : HasDerivAt (fun h:ℝ => A+h) 1 h := by
    simpa using (hasDerivAt_id h).const_add A
  have h₃ : HasDerivAt (fun h:ℝ => B-h+C) (-1) h := by
    simpa using (((hasDerivAt_id h).const_sub B).add_const C)
  have h₄ : HasDerivAt (fun h:ℝ => B-h) (-1) h := by
    simpa using ((hasDerivAt_id h).const_sub B)
  have ha' : A+h+C≠0 := by linarith
  have hb' : B-h+C≠0 := by linarith
  have e₁ := (Real.hasDerivAt_mul_log ha').comp h h₁
  have e₂ := (Real.hasDerivAt_mul_log ha.ne').comp h h₂
  have e₃ := (Real.hasDerivAt_mul_log hb').comp h h₃
  have e₄ := (Real.hasDerivAt_mul_log hb.ne').comp h h₄
  have hh := ((e₁.sub e₂).const_add (xlogx (A+B)-xlogx C-xlogx (A+B+C))).add (e₃.sub e₄)
  rw [he]
  have hval : gapLog C (A+h)-gapLog C (B-h) =
      (Real.log (A+h+C)+1)*1-(Real.log (A+h)+1)*1+
      ((Real.log (B-h+C)+1)*(-1)-(Real.log (B-h)+1)*(-1)) := by
    unfold gapLog
    ring
  rw [hval]
  exact hh

theorem transferLog_tangent (A B C h:ℝ) (ha:0<A) (hb:0<B) (hc:0≤C)
    (hh:0≤h) (hhB:h≤B) :
    transferLog A B C h≤transferLog A B C 0+h*(gapLog C A-gapLog C B) := by
  rcases eq_or_lt_of_le hh with h0|hp
  · rw [← h0,zero_mul,add_zero]
  have hcont : ContinuousOn (transferLog A B C) (Icc 0 h) := (continuous_transferLog A B C).continuousOn
  have hdif : DifferentiableOn ℝ (transferLog A B C) (Ioo 0 h) :=
    fun v hv => (transferLog_hasDerivAt A B C v (by linarith [hv.1]) (by linarith [hv.2]) hc).differentiableAt.differentiableWithinAt
  obtain ⟨v,hv,he⟩ := exists_deriv_eq_slope (transferLog A B C) hp hcont hdif
  have hd := (transferLog_hasDerivAt A B C v (by linarith [hv.1]) (by linarith [hv.2]) hc).deriv
  rw [hd] at he
  have hA := gapLog_antitone C hc ha (show A≤A+v by linarith [hv.1])
  have hB := gapLog_antitone C hc (show 0<B-v by linarith [hv.2]) (show B-v≤B by linarith [hv.1])
  have hle : gapLog C (A+v)-gapLog C (B-v)≤gapLog C A-gapLog C B := by linarith
  rw [he,sub_zero] at hle
  have h' := (div_le_iff₀ hp).mp hle
  linarith

theorem weightedEnvelope_transfer (A B C h:ℝ) (ha:0<A) (hb:0<B) (hc:0≤C)
    (hh:0≤h) (hhB:h≤B) :
    Real.exp (h*(gapLog C B-gapLog C A))*weightedEnvelope (A+h) (B-h) C≤
      weightedEnvelope A B C := by
  unfold weightedEnvelope
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hle := transferLog_tangent A B C h ha hb hc hh hhB
  unfold transferLog at hle
  rw [add_zero,sub_zero] at hle
  linarith

end YangEvenCuts
