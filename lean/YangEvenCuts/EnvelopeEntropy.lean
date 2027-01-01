import YangEvenCuts.EnvelopeTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace YangEvenCuts

noncomputable def fractionLog (q:ℝ) : ℝ := (1-q)*Real.log (1-q)-q*Real.log q

theorem fractionLog_rescale (n q:ℝ) (hn:0<n) (hq:0<q) (hqn:q<n) :
    n*fractionLog (q/n)=xlogx (n-q)-xlogx q-(n-2*q)*Real.log n := by
  unfold fractionLog xlogx
  have h1 : 1-q/n=(n-q)/n := by field_simp
  rw [h1,Real.log_div (by linarith : n-q≠0) hn.ne',Real.log_div hq.ne' hn.ne']
  field_simp
  ring

theorem logEnvelope_fraction (A B C:ℝ) (ha:0<A) (hb:0<B) (hc:0<C) :
    logEnvelope A B C =
      (A+B+C)*(fractionLog (A/(A+B+C))+fractionLog (B/(A+B+C))+fractionLog (C/(A+B+C))) := by
  have hn : 0<A+B+C := by positivity
  rw [mul_add,mul_add,fractionLog_rescale _ A hn ha (by linarith),
      fractionLog_rescale _ B hn hb (by linarith),fractionLog_rescale _ C hn hc (by linarith)]
  unfold logEnvelope
  rw [show A+B+C-A=B+C by ring,show A+B+C-B=A+C by ring,show A+B+C-C=A+B by ring]
  unfold xlogx
  ring

noncomputable def fractionEnvelopeTerm (a:ℝ) : ℝ :=
    (1-a)^(1-a)/a^a

theorem fractionEnvelopeTerm_pos (a:ℝ) (ha:0<a) (ha1:a<1) :
    0<fractionEnvelopeTerm a := by
  unfold fractionEnvelopeTerm
  exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos ha _)

theorem fractionEnvelopeTerm_log (a:ℝ) (ha:0<a) (ha1:a<1) :
    Real.log (fractionEnvelopeTerm a)=fractionLog a := by
  unfold fractionEnvelopeTerm fractionLog
  rw [Real.log_div (Real.rpow_pos_of_pos (by linarith : 0<1-a) _).ne'
      (Real.rpow_pos_of_pos ha _).ne',
      Real.log_rpow (by linarith),Real.log_rpow ha]

theorem weightedEnvelope_fraction (A B C:ℝ) (ha:0<A) (hb:0<B) (hc:0<C) :
    weightedEnvelope A B C =
      (fractionEnvelopeTerm (A/(A+B+C)))^(A+B+C)*
      (fractionEnvelopeTerm (B/(A+B+C)))^(A+B+C)*
      (fractionEnvelopeTerm (C/(A+B+C)))^(A+B+C) := by
  have hn : 0<A+B+C := by positivity
  have ha0 : 0<A/(A+B+C) := by positivity
  have hb0 : 0<B/(A+B+C) := by positivity
  have hc0 : 0<C/(A+B+C) := by positivity
  have ha1 : A/(A+B+C)<1 := (div_lt_one hn).mpr (by linarith)
  have hb1 : B/(A+B+C)<1 := (div_lt_one hn).mpr (by linarith)
  have hc1 : C/(A+B+C)<1 := (div_lt_one hn).mpr (by linarith)
  unfold weightedEnvelope
  rw [logEnvelope_fraction A B C ha hb hc,mul_add,mul_add,Real.exp_add,Real.exp_add,
    ← fractionEnvelopeTerm_log _ ha0 ha1,← fractionEnvelopeTerm_log _ hb0 hb1,
    ← fractionEnvelopeTerm_log _ hc0 hc1]
  rw [Real.rpow_def_of_pos (fractionEnvelopeTerm_pos _ ha0 ha1),
      Real.rpow_def_of_pos (fractionEnvelopeTerm_pos _ hb0 hb1),
      Real.rpow_def_of_pos (fractionEnvelopeTerm_pos _ hc0 hc1)]
  ring_nf

end YangEvenCuts
