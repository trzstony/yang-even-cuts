import YangEvenCuts.MajoranaSmallAngleIndices
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

theorem inverse_fresh_band_indices (A a b:ℝ) (hA:0 ≤ A) (ha:0 < a) (hb:2*a ≤ b):
    ∃ m:ℕ,Even m ∧ 0 < m ∧ (m:ℝ)*a ≤ A+b+4*a ∧
      ∃ S:Finset ℕ,S⊆Finset.range m ∧ b/2 ≤ (S.card:ℝ)*a ∧
        ∀ j∈S,A ≤ (j:ℝ)*a ∧ (j:ℝ)*a ≤ A+b:=by
  have hb0:0≤b:=by linarith
  let k:=⌈A/a⌉₊
  let q:=⌊b/a⌋₊
  let m:=2*⌈(A+b+a)/(2*a)⌉₊
  have hk:(k:ℝ)*a ≥ A:=(div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hk':(k:ℝ)*a<A+a:=by
    have H:=mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hA ha.le)) ha
    rw [add_mul,div_mul_cancel₀ _ ha.ne',one_mul] at H
    exact H
  have hq:(q:ℝ)*a ≤ b:=(le_div_iff₀ ha).mp (Nat.floor_le (by positivity : 0 ≤ b/a))
  have hq':b-a<(q:ℝ)*a:=by
    have H:=mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (b/a)) ha
    rw [add_mul,div_mul_cancel₀ _ ha.ne',one_mul] at H
    linarith
  have hm:(m:ℝ)*a ≥ A+b+a:=by
    have H: (A+b+a)/(2*a) ≤ (⌈(A+b+a)/(2*a)⌉₊:ℝ):=Nat.le_ceil _
    have H':=(div_le_iff₀ (by positivity:0<2*a)).mp H
    dsimp [m]
    push_cast
    nlinarith
  have hm':(m:ℝ)*a ≤ A+b+4*a:=by
    have H: (⌈(A+b+a)/(2*a)⌉₊:ℝ)<(A+b+a)/(2*a)+1:=Nat.ceil_lt_add_one (by positivity)
    have H':=mul_lt_mul_of_pos_right H (by positivity:0<2*a)
    rw [add_mul,div_mul_cancel₀ _ (by positivity:2*a≠0),one_mul] at H'
    dsimp [m]
    push_cast
    nlinarith
  have hmp:0 < m:=by
    by_contra! H
    have he:m=0:=by omega
    rw [he,Nat.cast_zero,zero_mul] at hm
    linarith
  let S:=Finset.Ico k (k+q)
  have hcard:S.card=q:=by simp [S,Nat.card_Ico]
  refine ⟨m,⟨⌈(A+b+a)/(2*a)⌉₊,by simp [m,two_mul]⟩,hmp,hm',S,?_,?_,?_⟩
  · intro j hj
    have hj':(j:ℝ)<(k:ℝ)+(q:ℝ):=by exact_mod_cast (Finset.mem_Ico.mp hj).2
    have hh:=mul_lt_mul_of_pos_right hj' ha
    rw [add_mul] at hh
    exact Finset.mem_range.mpr (by exact_mod_cast (lt_of_mul_lt_mul_right (show (j:ℝ)*a<(m:ℝ)*a by linarith) ha.le))
  · rw [hcard]; linarith
  · intro j hj
    have h1:(k:ℝ) ≤ (j:ℝ):=by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have h2:(j:ℝ)+1 ≤ (k:ℝ)+(q:ℝ):=by exact_mod_cast (show j+1 ≤ k+q from (Finset.mem_Ico.mp hj).2)
    have H1:=mul_le_mul_of_nonneg_right h1 ha.le
    have H2:=mul_le_mul_of_nonneg_right h2 ha.le
    rw [add_mul,one_mul,add_mul] at H2
    exact ⟨by linarith,by linarith⟩

end YangEvenCuts
