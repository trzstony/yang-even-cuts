import YangEvenCuts.PairedWedge
import YangEvenCuts.CutSplits
import YangEvenCuts.FlatCounting

/-! Explicit coordinate proof of the flat paired-power coefficients and the
attaining value in Theorem 1.1. -/
namespace YangEvenCuts
open scoped BigOperators

abbrev IntoCut {n i j : ℕ} (K : DetIndex n (i+j)) :=
  {p : DetIndex n i × DetIndex n j //
    Disjoint p.1.val p.2.val ∧ p.1.val ∪ p.2.val = K.val}

def intoCutEquiv {n i j : ℕ} (K : DetIndex n (i+j)) :
    IntoCut K ≃ CutsOf K where
  toFun p := ⟨p.val.1.val, Finset.mem_powersetCard.mpr
    ⟨fun a ha => p.property.2 ▸ Finset.mem_union_left _ ha, p.val.1.property⟩⟩
  invFun I := ⟨(cutFromSubset K I).val, (cutFromSubset K I).property,
    Finset.union_sdiff_of_subset (Finset.mem_powersetCard.mp I.property).1⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      change K.val \ p.val.1.val = p.val.2.val
      calc
        K.val \ p.val.1.val = (p.val.1.val ∪ p.val.2.val) \ p.val.1.val :=
          congrArg (fun S => S \ p.val.1.val) p.property.2.symm
        _ = p.val.2.val := split_sdiff ⟨p.val,p.property.1⟩
  right_inv I := by
    apply Subtype.ext
    rfl

theorem intoCut_card {n i j : ℕ} (K : DetIndex n (i+j)) :
    Fintype.card (IntoCut K) = (i+j).choose i := by
  rw [Fintype.card_congr (intoCutEquiv K), cutsOf_card]

theorem pairedMul_const {n i j : ℕ} (a b : ℂ) (K : DetIndex n (i+j)) :
    pairedMul (fun _ => a) (fun _ => b) K = ((i+j).choose i : ℂ) * (a*b) := by
  classical
  let P : DetIndex n i × DetIndex n j → Prop := fun p =>
    Disjoint p.1.val p.2.val ∧ p.1.val ∪ p.2.val = K.val
  let f : DetIndex n i × DetIndex n j → ℂ := fun p => if P p then a*b else 0
  calc
    pairedMul (fun _ => a) (fun _ => b) K = ∑ p, f p := by
      exact (Fintype.sum_prod_type f).symm
    _ = ∑ c : IntoCut K, f c.val := by
      have ht := Fintype.sum_subtype_add_sum_subtype P f
      have hz : (∑ c : {p // ¬P p}, f c.val) = 0 := by
        apply Finset.sum_eq_zero
        intro c _
        exact if_neg c.property
      rw [hz, add_zero] at ht
      exact ht.symm
    _ = ∑ _ : IntoCut K, a*b := by
      apply Finset.sum_congr rfl
      intro c _
      exact if_pos c.property
    _ = ((i+j).choose i : ℂ)*(a*b) := by
      simp only [Finset.sum_const, Finset.card_univ, intoCut_card, nsmul_eq_mul]

/-- A flat paired form has the same coefficient on every plane subset. -/
noncomputable def pairedConst (n j : ℕ) (a : ℂ) : PairedForm n j := fun _ => a

/-- Product of constant paired forms is again constant, with the exact
binomial multiplicity from disjoint splits. -/
theorem pairedMul_const_eq {n i j : ℕ} (a b : ℂ) :
    pairedMul (pairedConst n i a) (pairedConst n j b) =
      pairedConst n (i+j) (((i+j).choose i : ℂ)*(a*b)) := by
  funext K
  exact pairedMul_const a b K

/-- The basic coordinate pair two-form, i.e. the sum of the n standard
coordinate plane determinants. -/
noncomputable def coordinatePair (n : ℕ) : Form (2*n) 2 :=
  embedPaired (pairedConst n 1 1)

theorem twoPower_coordinatePair (n j : ℕ) :
    twoPower (coordinatePair n) j = embedPaired (pairedConst n j (j.factorial : ℂ)) := by
  induction j with
  | zero =>
    funext K
    have hz : K.val = ∅ := Finset.card_eq_zero.mp K.property
    let I : DetIndex n 0 := ⟨∅, Finset.card_empty⟩
    have hK : pairIndex I = K := by
      apply Subtype.ext
      simp [pairIndex, pairCoords, I, hz]
    rw [← hK, embedPaired_at]
    simp [twoPower, pairedConst]
  | succ j ih =>
    change regrade (by omega : 2*j+2=2*(j+1))
      (wedge (twoPower (coordinatePair n) j) (coordinatePair n)) = _
    rw [ih, coordinatePair, wedge_embedded, pairedMul_const_eq]
    congr 1
    funext K
    simp [pairedConst, Nat.choose_symm (by omega : j ≤ j+1),
      Nat.factorial_succ, Nat.cast_mul, mul_comm]

#print axioms pairedMul_const
#print axioms twoPower_coordinatePair
end YangEvenCuts
