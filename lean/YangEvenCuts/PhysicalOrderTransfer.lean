import YangEvenCuts.ScaledOrderTransfer

/-! Apply the checked shifted-degree volume comparison to the
physical annihilation/creation powers and then Lemma 4.1. -/
namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable local instance realGradeHilbertOrder (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance realGradeHilbertOrderFinite (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)

theorem physical_slot_power_bound {n k l m:ℕ} (w:Form (2*n) 2) (h:ℕ)
    (hbase:k+(2*h+l)+m=2*n) (hshift:(2*h+k)+l+m=2*n)
    (M K:ℝ) (hK:0≤K) (z:HilbertForm (2*n) m)
    (hB:∀ x y, |shiftedVolumeBilin hshift M z x y|≤K*‖x‖*‖y‖)
    (x:HilbertForm (2*n) k) :
    ‖((twoFormLower w)^h)
      (gradeEmbed (WithLp.ofLp (bilinRiesz (shiftedVolumeBilin hbase M z) x)))‖^2≤
      K^2*‖((star (twoFormLower w))^h) (gradeEmbed (WithLp.ofLp x))‖^2 := by
  have hh := grade_power_slot_transfer_quad w h hbase hshift M K hK z hB x
  rw [gradePowerAdjoint_norm,gradePowerCreate_norm] at hh
  exact hh

theorem normalized_slot_power_bound {n k l m:ℕ} (w:Form (2*n) 2) (h:ℕ)
    (hbase:k+(2*h+l)+m=2*n) (hshift:(2*h+k)+l+m=2*n)
    (M K R₁ R₂ C:ℝ) (hK:0≤K) (hR₁:0<R₁) (hR₂:0<R₂)
    (hC:(R₁/R₂)^h*K^2≤C) (z:HilbertForm (2*n) m)
    (hB:∀ x y, |shiftedVolumeBilin hshift M z x y|≤K*‖x‖*‖y‖)
    (x:HilbertForm (2*n) k) :
    (R₁/R₂)^h*‖((twoFormLower w)^h)
      (gradeEmbed (WithLp.ofLp (bilinRiesz (shiftedVolumeBilin hbase M z) x)))‖^2≤
      C*‖((star (twoFormLower w))^h) (gradeEmbed (WithLp.ofLp x))‖^2 := by
  have hh := physical_slot_power_bound w h hbase hshift M K hK z hB x
  have hp : 0≤(R₁/R₂)^h := by positivity
  calc
    _ ≤ (R₁/R₂)^h*(K^2*‖((star (twoFormLower w))^h) (gradeEmbed (WithLp.ofLp x))‖^2) :=
      mul_le_mul_of_nonneg_left hh hp
    _ = ((R₁/R₂)^h*K^2)*‖((star (twoFormLower w))^h) (gradeEmbed (WithLp.ofLp x))‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (sq_nonneg _)


/-- The shifted-volume bound incorporates the degree-transfer factor.
For h beyond the available particles the annihilation side is zero. -/
theorem physical_slot_all_powers {n k l m:ℕ} (w:Form (2*n) 2)
    (hbase:k+l+m=2*n) (M R₁ R₂ C:ℝ) (hR₁:0<R₁) (hR₂:0<R₂) (hC:0≤C)
    (z:HilbertForm (2*n) m)
    (hshift:∀ (h q:ℕ) (he:2*h+q=l), ∃ K:ℝ, 0≤K ∧ (R₁/R₂)^h*K^2≤C ∧
      ∀ x y, |shiftedVolumeBilin (show (2*h+k)+q+m=2*n by omega) M z x y|≤K*‖x‖*‖y‖)
    (x:HilbertForm (2*n) k) (h:ℕ) :
    (R₁/R₂)^h*‖((twoFormLower w)^h)
      (gradeEmbed (WithLp.ofLp (bilinRiesz (shiftedVolumeBilin hbase M z) x)))‖^2≤
      C*‖((star (twoFormLower w))^h) (gradeEmbed (WithLp.ofLp x))‖^2 := by
  by_cases he:2*h≤l
  · obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨K,hK,hKC,hB⟩ := hshift h q hq.symm
    clear hshift
    subst l
    exact normalized_slot_power_bound w h hbase (by omega) M K R₁ R₂ C hK hR₁ hR₂ hKC z hB x
  · rw [lower_power_grade_zero w _ h (by omega),norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
    positivity

/-- Lemma 4.2's slotwise exponential comparison, at the actual
normalized two-form scales, retaining the manuscript's factor 8. -/
theorem physical_slot_exponential_transfer {n k l m:ℕ} (w:Form (2*n) 2) (hw:IsUnit w)
    (hbase:k+l+m=2*n) (M R₁ R₂ C u:ℝ) (hR₁:0<R₁) (hR₂:0<R₂) (hC:0≤C)
    (hu₁:u/Real.sqrt R₁∈Set.Icc 0 orderedRadius)
    (hu₂:u/Real.sqrt R₂∈Set.Icc 0 orderedRadius)
    (z:HilbertForm (2*n) m)
    (hshift:∀ (h q:ℕ) (he:2*h+q=l), ∃ K:ℝ, 0≤K ∧ (R₁/R₂)^h*K^2≤C ∧
      ∀ x y, |shiftedVolumeBilin (show (2*h+k)+q+m=2*n by omega) M z x y|≤K*‖x‖*‖y‖)
    (x:HilbertForm (2*n) k) :
    expGramQuad (twoFormLower w) (gradeEmbed (WithLp.ofLp (bilinRiesz (shiftedVolumeBilin hbase M z) x)))
      (u/Real.sqrt R₂)≤
      8*C*expGramQuad (twoFormLower w) (gradeEmbed (WithLp.ofLp x)) (u/Real.sqrt R₁) := by
  let y := gradeEmbed (WithLp.ofLp (bilinRiesz (shiftedVolumeBilin hbase M z) x))
  let v := gradeEmbed (WithLp.ofLp x)
  have hlo := (twoForm_ordered_power w hw false y _ hu₂).1
  have hhi := (twoForm_ordered_power w hw true v _ hu₁).2
  exact exp_scaled_transfer_of_powers (star (twoFormLower w)) (twoFormLower w) (twoFormLower w) (twoFormLower w)
    v y n R₁ R₂ C u hR₁ hR₂ hC
    (fun h _ => physical_slot_all_powers w hbase M R₁ R₂ C hR₁ hR₂ hC z hshift x h)
    hlo hhi

#print axioms physical_slot_exponential_transfer
end YangEvenCuts
