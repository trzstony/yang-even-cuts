import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace YangEvenCuts
open Filter
open scoped Topology
set_option maxHeartbeats 400000

theorem transport_stirling_telescoping (n k:ℕ) (hn:0<n):
    Real.log (Stirling.stirlingSeq n)-Real.log (Stirling.stirlingSeq (n+k))≤
      1/(12*(n:ℝ))-1/(12*((n+k:ℕ):ℝ)):=by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep:=Stirling.log_stirlingSeq_sdiff_le (n+k)
    have hpos:0<((n+k:ℕ):ℝ):=by exact_mod_cast (show 0<n+k by omega)
    have hsplit:1/(12*((n+k:ℕ):ℝ)*(((n+k:ℕ):ℝ)+1))=
        1/(12*((n+k:ℕ):ℝ))-1/(12*(((n+k:ℕ):ℝ)+1)):=by
      field_simp
      <;> ring
    rw [hsplit] at hstep
    rw [show n+(k+1)=n+k+1 by omega,Nat.cast_add,Nat.cast_one]
    linarith only [ih,hstep]

theorem transport_stirling_sharp (n:ℕ) (hn:0<n):
    0≤Real.log (Stirling.stirlingSeq n)-Real.log (Real.sqrt Real.pi) ∧
    Real.log (Stirling.stirlingSeq n)-Real.log (Real.sqrt Real.pi)≤1/(12*(n:ℝ)):=by
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log (Real.sqrt_pos.2 Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hn.ne'))
  · have ht:Tendsto (fun k:ℕ=>Real.log (Stirling.stirlingSeq (n+k))) atTop (𝓝 (Real.log (Real.sqrt Real.pi))):=by
      have h:=Stirling.tendsto_stirlingSeq_sqrt_pi.comp (show Tendsto (fun k:ℕ=>n+k) atTop atTop by simpa [Nat.add_comm] using tendsto_add_atTop_nat n)
      exact (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp h
    apply le_of_tendsto (tendsto_const_nhds.sub ht)
    filter_upwards with k
    exact (transport_stirling_telescoping n k hn).trans (sub_le_self _ (by positivity))

theorem transport_log_factorial_sharp (n:ℕ) (hn:0<n):
    let err:=Real.log (n.factorial:ℝ)-((n:ℝ)*Real.log n-(n:ℝ)+(1/2:ℝ)*Real.log (2*Real.pi*(n:ℝ)))
    0≤err ∧ err≤1/(12*(n:ℝ)):=by
  have h:=transport_stirling_sharp n hn
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  have he:=Stirling.log_stirlingSeq_formula n
  rw [Real.log_div hn'.ne' (Real.exp_pos _).ne',Real.log_exp] at he
  rw [Real.log_sqrt Real.pi_pos.le] at h
  change 0≤_ ∧ _≤_
  have hlog:Real.log (2*Real.pi*(n:ℝ))=Real.log (2*(n:ℝ))+Real.log Real.pi:=by
    rw [show 2*Real.pi*(n:ℝ)=2*(n:ℝ)*Real.pi by ring,Real.log_mul (by positivity) Real.pi_pos.ne']
  rw [hlog]
  constructor <;> linarith only [h.1,h.2,he]
end YangEvenCuts
