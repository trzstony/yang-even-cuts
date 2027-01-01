import YangEvenCuts.WickSwapNumeric

namespace YangEvenCuts
open scoped BigOperators

/-- The odd anticommutator's positive-loss terms start at loss two.
Both even and odd residual degrees are covered by the two-step ratios. -/
theorem wickOddTerm_uniform {B:ℝ} (hB:0<B) {J a:ℕ} (hJ:1≤J)
    (haJ:a≤2*J) (ha:Odd a) (hr:64*(J:ℝ)^3/B≤1) :
    ∀ h:ℕ,2≤h→h≤a→wickSwapTerm B J a a h≤64*(J:ℝ)^3/B := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih=>
    intro hh hha
    by_cases h2:h=2
    · subst h
      exact wickSwapTerm_two hB hJ hha hha haJ haJ
    · by_cases h3:h=3
      · subst h
        have hz:=wickSwapTerm_step hB hJ (a:=a) (c:=a) (h:=1) hha hha haJ haJ
        have h1:wickSwapTerm B J a a 1≤1:=by
          rw [wickSwapTerm,pow_one,wickDrop_one_odd hB hJ ha]
          have hJ0:1≤(J:ℝ):=by exact_mod_cast hJ
          have hJp:0<(J:ℝ):=by positivity
          field_simp
          nlinarith
        exact hz.trans (mul_le_of_le_one_right (by positivity) h1)
      · have hp:=ih (h-2) (by omega) (by omega) (by omega)
        have hs:=wickSwapTerm_step hB hJ (a:=a) (c:=a) (h:=h-2) (by omega) (by omega) haJ haJ
        rw [show h-2+2=h by omega] at hs
        exact hs.trans ((mul_le_of_le_one_left (wickSwapTerm_nonneg hB hJ a a (h-2)) hr).trans hp)

theorem wickOdd_numeric_sum {q:ℕ} (hq:2≤q) (hbig:600002≤(q:ℝ)^(1/1000:ℝ))
    {B:ℝ} (hB:(q:ℝ)/4≤B) {a:ℕ} (ha:a≤2*wickJ q) (ho:Odd a) :
    2*(∑ h∈Finset.Icc 2 a,wickSwapTerm B (wickJ q) a a h)≤(q:ℝ)^(-(2/5:ℝ)) := by
  obtain ⟨hJ,hJq,_,_⟩:=wickStableNumeric hq hbig
  have hq1:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  have hq0:0<(q:ℝ):=by positivity
  have hB0:0<B:=by linarith
  have hJr:(wickJ q:ℝ)≤(q:ℝ)^(1/1000:ℝ):=Nat.floor_le (by positivity)
  obtain ⟨_,_,h₃⟩:=wickSwap_numeric_terms hq1 hB hJr hbig
  have hM:(q:ℝ)^(-(9/20:ℝ))≤1:=by
    rw [←Real.rpow_zero (q:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  have hpoint:=wickOddTerm_uniform hB0 hJ ha ho (h₃.trans hM)
  have hcard: (Finset.Icc 2 a).card≤2*wickJ q:=by rw [Nat.card_Icc]; omega
  have hcard':((Finset.Icc 2 a).card:ℝ)≤2*(wickJ q:ℝ):=by exact_mod_cast hcard
  calc
    _ ≤ 2*(∑ h∈Finset.Icc 2 a,(q:ℝ)^(-(9/20:ℝ))):=by
      gcongr with h hh
      have hm:=Finset.mem_Icc.mp hh
      exact (hpoint h hm.1 hm.2).trans h₃
    _ = 2*((Finset.Icc 2 a).card:ℝ)*(q:ℝ)^(-(9/20:ℝ)):=by simp; ring
    _ ≤ 4*(wickJ q:ℝ)*(q:ℝ)^(-(9/20:ℝ)):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ ≤ 4*(q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(-(9/20:ℝ)):=by gcongr
    _ ≤ (q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(-(9/20:ℝ)):=by gcongr; linarith
    _ = (q:ℝ)^(2/1000-9/20:ℝ):=by rw [←Real.rpow_add hq0,←Real.rpow_add hq0]; congr 1 <;> ring
    _ ≤ _:=Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)

theorem wickOdd_numeric_sum_strong {q:ℕ} (hq:2≤q) (hbig:600002≤(q:ℝ)^(1/1000:ℝ))
    {B:ℝ} (hB:(q:ℝ)/4≤B) {a:ℕ} (ha:a≤2*wickJ q) (ho:Odd a) :
    2*(∑ h∈Finset.Icc 2 a,wickSwapTerm B (wickJ q) a a h)≤(q:ℝ)^(-(11/25:ℝ)) := by
  obtain ⟨hJ,hJq,_,_⟩:=wickStableNumeric hq hbig
  have hq1:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  have hq0:0<(q:ℝ):=by positivity
  have hB0:0<B:=by linarith
  have hJr:(wickJ q:ℝ)≤(q:ℝ)^(1/1000:ℝ):=Nat.floor_le (by positivity)
  obtain ⟨_,_,h₃⟩:=wickSwap_numeric_terms hq1 hB hJr hbig
  have hM:(q:ℝ)^(-(9/20:ℝ))≤1:=by
    rw [←Real.rpow_zero (q:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  have hpoint:=wickOddTerm_uniform hB0 hJ ha ho (h₃.trans hM)
  have hcard: (Finset.Icc 2 a).card≤2*wickJ q:=by rw [Nat.card_Icc]; omega
  have hcard':((Finset.Icc 2 a).card:ℝ)≤2*(wickJ q:ℝ):=by exact_mod_cast hcard
  calc
    _ ≤ 2*(∑ h∈Finset.Icc 2 a,(q:ℝ)^(-(9/20:ℝ))):=by
      gcongr with h hh
      have hm:=Finset.mem_Icc.mp hh
      exact (hpoint h hm.1 hm.2).trans h₃
    _ = 2*((Finset.Icc 2 a).card:ℝ)*(q:ℝ)^(-(9/20:ℝ)):=by simp; ring
    _ ≤ 4*(wickJ q:ℝ)*(q:ℝ)^(-(9/20:ℝ)):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ ≤ 4*(q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(-(9/20:ℝ)):=by gcongr
    _ ≤ (q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(-(9/20:ℝ)):=by gcongr; linarith
    _ = (q:ℝ)^(2/1000-9/20:ℝ):=by rw [←Real.rpow_add hq0,←Real.rpow_add hq0]; congr 1 <;> ring
    _ ≤ _:=Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)

end YangEvenCuts
