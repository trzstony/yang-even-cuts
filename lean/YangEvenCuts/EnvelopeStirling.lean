import YangEvenCuts.EnvelopeTransfer
import YangEvenCuts.Foundations
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds

namespace YangEvenCuts

noncomputable def stirlingError (n:ℕ) : ℝ := Real.log (Stirling.stirlingSeq n)

theorem stirlingError_bounds {n:ℕ} (hn:0<n) : 0≤stirlingError n ∧ stirlingError n≤1 := by
  have hl := Stirling.sqrt_pi_le_stirlingSeq hn.ne'
  have hπ : 1≤Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have h1 : 1≤Stirling.stirlingSeq n := hπ.trans hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hu := Stirling.stirlingSeq'_antitone (show 0≤k from Nat.zero_le _)
  change Stirling.stirlingSeq (k+1)≤Stirling.stirlingSeq 1 at hu
  rw [Stirling.stirlingSeq_one] at hu
  have hs : 1≤Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have he : Real.exp 1/Real.sqrt 2≤Real.exp 1 :=
    div_le_self (Real.exp_pos _).le hs
  unfold stirlingError
  exact ⟨Real.log_nonneg h1, (Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) (hu.trans he)).trans_eq (Real.log_exp _)⟩

theorem logFactorial_exact (n:ℕ) (hn:0<n) :
    Real.log (n.factorial:ℝ) =
    xlogx n-(n:ℝ)+(1/2)*Real.log (2*(n:ℝ))+stirlingError n := by
  have h := Stirling.log_stirlingSeq_formula n
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  rw [Real.log_div hn'.ne' (Real.exp_pos _).ne',Real.log_exp] at h
  unfold stirlingError xlogx
  linarith

noncomputable def stirlingGeom (r s t:ℕ) : ℝ :=
    2*((r:ℝ)+s+t)*r*s*t/(((r:ℝ)+s)*((s:ℝ)+t)*((t:ℝ)+r))

noncomputable def stirlingRatioError (r s t:ℕ) : ℝ :=
    stirlingError r+stirlingError s+stirlingError t+stirlingError (r+s+t)-
    stirlingError (r+s)-stirlingError (s+t)-stirlingError (t+r)

theorem stirlingRatioError_bounds (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t) :
    -3≤stirlingRatioError r s t ∧ stirlingRatioError r s t≤4 := by
  obtain ⟨a,b⟩ := stirlingError_bounds hr
  obtain ⟨c,d⟩ := stirlingError_bounds hs
  obtain ⟨e,f⟩ := stirlingError_bounds ht
  obtain ⟨g,h⟩ := stirlingError_bounds (show 0<r+s+t by omega)
  obtain ⟨i,j⟩ := stirlingError_bounds (show 0<r+s by omega)
  obtain ⟨k,l⟩ := stirlingError_bounds (show 0<s+t by omega)
  obtain ⟨m,n⟩ := stirlingError_bounds (show 0<t+r by omega)
  unfold stirlingRatioError
  constructor <;> linarith

theorem logEnvelope_yang_exact (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t) :
    Real.log (weightedEnvelope r s t/yang r s t) =
      (1/2)*Real.log (stirlingGeom r s t)+stirlingRatioError r s t := by
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hs' : 0<(s:ℝ) := by exact_mod_cast hs
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  rw [Real.log_div (weightedEnvelope_pos _ _ _).ne' (yang_pos _ _ _).ne']
  unfold weightedEnvelope
  rw [Real.log_exp]
  unfold yang
  rw [Real.log_div (by positivity) (by positivity)]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  rw [logFactorial_exact (r+s) (by omega),logFactorial_exact (s+t) (by omega),
      logFactorial_exact (t+r) (by omega),logFactorial_exact (r+s+t) (by omega),
      logFactorial_exact r hr,logFactorial_exact s hs,logFactorial_exact t ht]
  unfold logEnvelope stirlingRatioError stirlingGeom xlogx
  rw [Real.log_div (by positivity) (by positivity)]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  push_cast
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  rw [show (t:ℝ)+r=r+t by ring]
  ring

end YangEvenCuts
