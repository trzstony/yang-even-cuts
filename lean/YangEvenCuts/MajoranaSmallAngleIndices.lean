import YangEvenCuts.MajoranaSmallAngleNumeric
import Mathlib.Algebra.Order.Floor.Semiring

namespace YangEvenCuts
open scoped BigOperators

/-- A consecutive interval of at least 2/h admissible indices before
    the least even integer above (A+4)/h. -/
theorem smallAngle_indices (A h:ℝ) (hA:0≤A) (hh:0<h) (hh1:h≤1) :
    ∃ m:ℕ,Even m ∧ (m:ℝ)*h≤A+6 ∧ (A+4)≤(m:ℝ)*h ∧
      ∃ S:Finset ℕ,S⊆Finset.range m ∧ 2≤(S.card:ℝ)*h ∧
        ∀ j∈S,A≤(j:ℝ)*h ∧ (j:ℝ)*h≤A+4 := by
  let m:=2*⌈(A+4)/(2*h)⌉₊
  let k:=⌈A/h⌉₊
  let n:=⌊3/h⌋₊
  have hk₁:A≤(k:ℝ)*h:=by
    have H: A/h≤(k:ℝ):=Nat.le_ceil _
    exact (div_le_iff₀ hh).mp H
  have hk₂:(k:ℝ)*h<A+h:=by
    have H:(k:ℝ)<A/h+1:=Nat.ceil_lt_add_one (div_nonneg hA hh.le)
    have H':=(mul_lt_mul_of_pos_right H hh)
    rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at H'
    exact H'
  have hn₁:(n:ℝ)*h≤3:=by
    have H:(n:ℝ)≤3/h:=Nat.floor_le (by positivity)
    exact (le_div_iff₀ hh).mp H
  have hn₂:2<(n:ℝ)*h+h-1+1:=by
    have H:3/h<(n:ℝ)+1:=Nat.lt_floor_add_one _
    have H':=mul_lt_mul_of_pos_right H hh
    rw [div_mul_cancel₀ _ hh.ne',add_mul,one_mul] at H'
    linarith
  have hn₃:2≤(n:ℝ)*h:=by
    have H:3/h<(n:ℝ)+1:=Nat.lt_floor_add_one _
    have H':=mul_lt_mul_of_pos_right H hh
    rw [div_mul_cancel₀ _ hh.ne',add_mul,one_mul] at H'
    linarith
  have hm₁:A+4≤(m:ℝ)*h:=by
    have H:(A+4)/(2*h)≤(⌈(A+4)/(2*h)⌉₊:ℝ):=Nat.le_ceil _
    have H':=(div_le_iff₀ (by positivity :0<2*h)).mp H
    dsimp only [m]
    push_cast
    nlinarith
  have hm₂:(m:ℝ)*h≤A+6:=by
    have H:(⌈(A+4)/(2*h)⌉₊:ℝ)<(A+4)/(2*h)+1:=Nat.ceil_lt_add_one (by positivity)
    have H':=mul_lt_mul_of_pos_right H (by positivity :0<2*h)
    rw [add_mul,div_mul_cancel₀ _ (by positivity :2*h≠0),one_mul] at H'
    dsimp only [m]
    push_cast
    nlinarith
  let S:Finset ℕ:=Finset.Ico k (k+n)
  have hcard:S.card=n:=by simp [S,Nat.card_Ico]
  refine ⟨m,⟨⌈(A+4)/(2*h)⌉₊,by simp [m,two_mul]⟩,hm₂,hm₁,S,?_,?_,?_⟩
  · intro j hj
    have hj':j<k+n:=(Finset.mem_Ico.mp hj).2
    have hjr:(j:ℝ)<(k:ℝ)+(n:ℝ):=by exact_mod_cast hj'
    have hjh:=mul_lt_mul_of_pos_right hjr hh
    rw [add_mul] at hjh
    have hlt:(j:ℝ)*h<(m:ℝ)*h:=by linarith
    exact Finset.mem_range.mpr (by exact_mod_cast (lt_of_mul_lt_mul_right hlt hh.le))
  · rw [hcard]; exact hn₃
  · intro j hj
    have hj':=Finset.mem_Ico.mp hj
    have hjl:(k:ℝ)≤(j:ℝ):=by exact_mod_cast hj'.1
    have hjr:(j:ℝ)<(k:ℝ)+(n:ℝ):=by exact_mod_cast hj'.2
    have hl:=mul_le_mul_of_nonneg_right hjl hh.le
    have hu:=mul_lt_mul_of_pos_right hjr hh
    rw [add_mul] at hu
    exact ⟨by linarith,by linarith⟩

theorem smallAngle_window_exp (P L h:ℝ) (hL:0<L) (hP:L≤P) (j:ℕ)
    (hj₁:Real.log (P/L)≤(j:ℝ)*h) (hj₂:(j:ℝ)*h≤Real.log (P/L)+4) :
    Real.exp (-4)*L≤P*Real.exp (-(j:ℝ)*h) ∧ P*Real.exp (-(j:ℝ)*h)≤L := by
  have hp:0<P:=hL.trans_le hP
  have he:Real.exp (-Real.log (P/L))=L/P:=by
    rw [Real.exp_neg,Real.exp_log (by positivity),inv_div]
  have hl:Real.exp (-(Real.log (P/L)+4))≤Real.exp (-(j:ℝ)*h):=Real.exp_le_exp.mpr (by linarith)
  have hu:Real.exp (-(j:ℝ)*h)≤Real.exp (-Real.log (P/L)):=Real.exp_le_exp.mpr (by linarith)
  rw [show -(Real.log (P/L)+4)= -Real.log (P/L)+(-4) by ring,Real.exp_add,he] at hl
  rw [he] at hu
  have hel:P*(L/P*Real.exp (-4))=Real.exp (-4)*L:=by field_simp
  have heu:P*(L/P)=L:=by field_simp
  exact ⟨hel ▸ mul_le_mul_of_nonneg_left hl hp.le,heu ▸ mul_le_mul_of_nonneg_left hu hp.le⟩

end YangEvenCuts
