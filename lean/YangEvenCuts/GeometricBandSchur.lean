import YangEvenCuts.BandSchur
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist

/-! Dimension-free row and column sums of an exponentially decaying
band kernel. Reindex the two half-lines by their distances. -/
namespace YangEvenCuts
open scoped BigOperators

theorem finite_geometric_dist_sum (S:Finset ℕ) (j:ℕ) (r:ℝ) (hr:0≤r) (hr1:r<1) :
    ∑ k∈S,r^(Nat.dist k j) ≤ 2*(1-r)⁻¹ := by
  classical
  let L := S.filter (fun k => k≤j)
  let R := S.filter (fun k => ¬k≤j)
  have hsplit : (∑ k∈S,r^(Nat.dist k j)) =
      (∑ k∈L,r^(Nat.dist k j))+(∑ k∈R,r^(Nat.dist k j)) := by
    exact (Finset.sum_filter_add_sum_filter_not S (fun k => k≤j) (fun k => r^(Nat.dist k j))).symm
  have hsum := summable_geometric_of_lt_one hr hr1
  have hL : ∑ k∈L,r^(Nat.dist k j)≤(1-r)⁻¹ := by
    calc
      _ = ∑ n∈L.image (fun k => Nat.dist k j),r^n := by
        symm
        apply Finset.sum_image
        intro a ha b hb he
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        change Nat.dist a j = Nat.dist b j at he
        rw [Nat.dist_eq_sub_of_le ha',Nat.dist_eq_sub_of_le hb'] at he
        omega
      _ ≤ ∑' n:ℕ,r^n := hsum.sum_le_tsum _ (fun i _ => by positivity)
      _ = _ := tsum_geometric_of_lt_one hr hr1
  have hR : ∑ k∈R,r^(Nat.dist k j)≤(1-r)⁻¹ := by
    calc
      _ = ∑ n∈R.image (fun k => Nat.dist k j),r^n := by
        symm
        apply Finset.sum_image
        intro a ha b hb he
        have ha' : j≤a := by have := (Finset.mem_filter.mp ha).2; omega
        have hb' : j≤b := by have := (Finset.mem_filter.mp hb).2; omega
        change Nat.dist a j = Nat.dist b j at he
        rw [Nat.dist_eq_sub_of_le_right ha',Nat.dist_eq_sub_of_le_right hb'] at he
        omega
      _ ≤ ∑' n:ℕ,r^n := hsum.sum_le_tsum _ (fun i _ => by positivity)
      _ = _ := tsum_geometric_of_lt_one hr hr1
  rw [hsplit]
  linarith

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem band_exp_schur (A X:EndOp E) (C c:ℝ) (hC:0≤C) (hc:0<c)
    (hblock : ∀ k j, k∈bandSupport A → j∈bandSupport A → ∀ x:gramBand A j,
      ‖bandBlock A k j X x‖≤C*Real.exp (-c*(Nat.dist k j:ℝ))*‖x‖)
    (x:E) :
    ‖X x‖≤(2*C*(1-Real.exp (-c))⁻¹)*‖x‖ := by
  let r := Real.exp (-c)
  have hr : 0≤r := Real.exp_nonneg _
  have hr1 : r<1 := by dsimp [r]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have he (n:ℕ) : Real.exp (-c*(n:ℝ))=r^n := by
    rw [mul_comm,Real.exp_nat_mul]
  let S := bandSupport A
  let K : ℕ→ℕ→ℝ := fun k j => C*r^Nat.dist k j
  have hK : ∀ k j,0≤K k j := by intro k j; dsimp [K]; positivity
  have hM : 0≤2*C*(1-r)⁻¹ := by positivity
  have hrw (k:ℕ) : ∑ j∈S,K k j≤2*C*(1-r)⁻¹ := by
    unfold K
    rw [← Finset.mul_sum]
    have h := finite_geometric_dist_sum S k r hr hr1
    calc
      _ ≤ C*(2*(1-r)⁻¹) := mul_le_mul_of_nonneg_left (by simpa only [Nat.dist_comm k] using h) hC
      _ = _ := by ring
  have hcl (j:ℕ) : ∑ k∈S,K k j≤2*C*(1-r)⁻¹ := by
    unfold K
    rw [← Finset.mul_sum]
    calc
      _ ≤ C*(2*(1-r)⁻¹) := mul_le_mul_of_nonneg_left (finite_geometric_dist_sum S j r hr hr1) hC
      _ = _ := by ring
  exact band_schur_bound A X K _ hM hK (fun k _ => hrw k) (fun j _ => hcl j)
    (fun k j hk hj x => by simpa only [K,he] using hblock k j hk hj x) x

#print axioms band_exp_schur
end
end YangEvenCuts
