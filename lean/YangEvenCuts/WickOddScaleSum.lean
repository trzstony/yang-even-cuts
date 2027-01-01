import YangEvenCuts.WickOddNumeric
import YangEvenCuts.WickOddCost

namespace YangEvenCuts
open scoped BigOperators

theorem wickOdd_scaled_cost {q a d:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B:ℝ) (hB:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1) (ha:a≤2*wickJ q) (ho:Odd a)
    (v w:Form (d+d) a) (hw:gradeEmbed w=wickSharp (gradeEmbed v)) :
    (∑ h∈Finset.Icc 2 a,(wickT B (wickJ q) (a-h))^2*
      wickOddErrorCost b a h (gradeEmbed v) (gradeEmbed w)) ≤
      (q:ℝ)^(-(2/5:ℝ))*(wickT B (wickJ q) a)^2*‖gradeEmbed v‖^2 := by
  let J:=wickJ q
  have hJ:1≤J:=(wickStableNumeric hq hlarge).1
  have hB0:0<B:=by
    have hq0:0<(q:ℝ):=by positivity
    linarith
  have hT:0<wickT B J a:=wickT_pos hB0 hJ a
  calc
    _ ≤ ∑ h∈Finset.Icc 2 a,(wickT B J (a-h))^2*(2*(8*(J:ℝ))^h*‖gradeEmbed v‖^2) := by
      apply Finset.sum_le_sum
      intro h hh
      exact mul_le_mul_of_nonneg_left (wickOddErrorCost_cap b hb hb' v w ho ha (Finset.mem_Icc.mp hh).1 hw) (sq_nonneg _)
    _ = (2*(∑ h∈Finset.Icc 2 a,wickSwapTerm B J a a h))*(wickT B J a)^2*‖gradeEmbed v‖^2 := by
      rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      unfold wickSwapTerm wickDrop
      field_simp
      <;> ring
    _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (wickOdd_numeric_sum hq hlarge hB ha ho) (sq_nonneg _)) (sq_nonneg _)

theorem wickOdd_scaled_cost_prev {q a d:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B:ℝ) (hB:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1) (ha:a≤2*wickJ q) (ho:Odd a)
    (v w:Form (d+d) a) (hw:gradeEmbed w=wickSharp (gradeEmbed v)) :
    (∑ h∈Finset.Icc 2 a,(wickT B (wickJ q) (a-h))^2*
      wickOddErrorCost b a h (gradeEmbed v) (gradeEmbed w)) ≤
      (q:ℝ)^(-(2/5:ℝ))*(wickT B (wickJ q) (a-1))^2*‖gradeEmbed v‖^2 := by
  let J:=wickJ q
  have hJ:1≤J:=(wickStableNumeric hq hlarge).1
  have hB0:0<B:=by
    have hq0:0<(q:ℝ):=by positivity
    linarith
  have hT:0<wickT B J a:=wickT_pos hB0 hJ a
  calc
    _ ≤ ∑ h∈Finset.Icc 2 a,(wickT B J (a-h))^2*(2*(8*(J:ℝ))^h*‖gradeEmbed v‖^2) := by
      apply Finset.sum_le_sum
      intro h hh
      exact mul_le_mul_of_nonneg_left (wickOddErrorCost_cap b hb hb' v w ho ha (Finset.mem_Icc.mp hh).1 hw) (sq_nonneg _)
    _ = (2*(∑ h∈Finset.Icc 2 a,wickSwapTerm B J a a h))*(wickT B J a)^2*‖gradeEmbed v‖^2 := by
      rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      unfold wickSwapTerm wickDrop
      field_simp
      <;> ring
    _ ≤ (q:ℝ)^(-(11/25:ℝ))*(wickT B J a)^2*‖gradeEmbed v‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (wickOdd_numeric_sum_strong hq hlarge hB ha ho) (sq_nonneg _)) (sq_nonneg _)
    _ ≤ _ := by
      have ht:wickT B J a=3*(J:ℝ)*wickT B J (a-1):=by
        have hh:=wickDrop_one_odd hB0 hJ ho
        unfold wickDrop at hh
        have hJp:0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
        field_simp at hh
        linarith
      have hq1:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
      have hq0:0<(q:ℝ):=by positivity
      have hJr:(J:ℝ)≤(q:ℝ)^(1/1000:ℝ):=Nat.floor_le (by positivity)
      have hnum:(q:ℝ)^(-(11/25:ℝ))*(3*(J:ℝ))^2≤(q:ℝ)^(-(2/5:ℝ)):=by
        calc
          _ ≤ (q:ℝ)^(-(11/25:ℝ))*(3*(q:ℝ)^(1/1000:ℝ))^2:=by gcongr
          _ ≤ (q:ℝ)^(-(11/25:ℝ))*(q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(1/1000:ℝ):=by
            have h9:9≤(q:ℝ)^(1/1000:ℝ):=by linarith
            nlinarith [mul_le_mul_of_nonneg_right h9 (show 0≤(q:ℝ)^(-(11/25:ℝ))*((q:ℝ)^(1/1000:ℝ))^2 by positivity)]
          _ = (q:ℝ)^(-(11/25:ℝ)+3/1000):=by rw [←Real.rpow_add hq0,←Real.rpow_add hq0,←Real.rpow_add hq0]; congr 1 <;> ring
          _ ≤ _:=Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      rw [ht, mul_pow]
      calc
        _ = ((q:ℝ)^(-(11/25:ℝ))*(3*(J:ℝ))^2)*(wickT B J (a-1))^2*‖gradeEmbed v‖^2:=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (sq_nonneg _)) (sq_nonneg _)

end YangEvenCuts
