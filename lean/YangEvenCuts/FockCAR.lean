import YangEvenCuts.Foundations

/-! Full inhomogeneous determinant-coordinate Fock space, and the
canonical creation/removal operators in the increasing wedge convention.
This is the operator foundation for Sections 2, 4 and 5. -/
namespace YangEvenCuts

abbrev Fock (d : ℕ) := Finset (Fin d) → ℂ

def occSign {d : ℕ} (a : Fin d) (S : Finset (Fin d)) : ℂ :=
  (-1 : ℂ) ^ (S.filter (fun i => i < a)).card

noncomputable def creation {d : ℕ} (a : Fin d) (ψ : Fock d) : Fock d :=
  fun S => if a ∈ S then occSign a S * ψ (S.erase a) else 0

noncomputable def removal {d : ℕ} (a : Fin d) (ψ : Fock d) : Fock d :=
  fun S => if a ∈ S then 0 else occSign a S * ψ (insert a S)

theorem occSign_sq {d : ℕ} (a : Fin d) (S : Finset (Fin d)) :
    occSign a S * occSign a S = 1 := by
  unfold occSign
  rw [← mul_pow]
  norm_num

theorem occSign_star {d : ℕ} (a : Fin d) (S : Finset (Fin d)) :
    star (occSign a S) = occSign a S := by
  simp [occSign, star_pow]

theorem occSign_insert_self {d : ℕ} (a : Fin d) (S : Finset (Fin d)) :
    occSign a (insert a S) = occSign a S := by
  unfold occSign
  congr 1
  rw [Finset.filter_insert]
  simp

theorem occSign_erase_self {d : ℕ} (a : Fin d) (S : Finset (Fin d)) :
    occSign a (S.erase a) = occSign a S := by
  by_cases h : a ∈ S
  · have he := occSign_insert_self a (S.erase a)
    simpa [Finset.insert_erase h] using he.symm
  · simp [Finset.erase_eq_of_notMem h]

/-- Inserting a distinct earlier coordinate switches the sign, whereas
inserting a later coordinate leaves it unchanged. -/
theorem occSign_insert {d : ℕ} (a b : Fin d) (S : Finset (Fin d)) (hb : b ∉ S) :
    occSign a (insert b S) = if b < a then -occSign a S else occSign a S := by
  unfold occSign
  rw [Finset.filter_insert]
  split
  · rename_i h
    rw [Finset.card_insert_of_notMem (fun he => hb (Finset.mem_filter.mp he).1)]
    simp [pow_succ]
  · rfl

theorem occSign_erase {d : ℕ} (a b : Fin d) (S : Finset (Fin d)) (hb : b ∈ S) :
    occSign a (S.erase b) = if b < a then -occSign a S else occSign a S := by
  have h := occSign_insert a b (S.erase b) (Finset.notMem_erase b S)
  rw [Finset.insert_erase hb] at h
  by_cases hlt : b<a
  · simp only [hlt, ite_true] at h ⊢
    rw [h, neg_neg]
  · simp only [hlt, ite_false] at h ⊢
    exact h.symm

/-- Diagonal canonical anticommutator, {a_a,a_a†}=1. -/
theorem car_diagonal {d : ℕ} (a : Fin d) (ψ : Fock d) :
    removal a (creation a ψ) + creation a (removal a ψ) = ψ := by
  funext S
  by_cases h : a ∈ S
  · simp [creation, removal, h, occSign_erase_self, ← mul_assoc,
      occSign_sq, Finset.insert_erase h]
  · simp [creation, removal, h, occSign_insert_self, ← mul_assoc, occSign_sq]

theorem creation_nilpotent {d : ℕ} (a : Fin d) (ψ : Fock d) :
    creation a (creation a ψ) = 0 := by
  funext S
  by_cases h : a ∈ S <;> simp [creation, h]

theorem removal_nilpotent {d : ℕ} (a : Fin d) (ψ : Fock d) :
    removal a (removal a ψ) = 0 := by
  funext S
  by_cases h : a ∈ S <;> simp [removal, h]

/-- Off-diagonal mixed canonical anticommutator. -/
theorem car_mixed_distinct {d : ℕ} (a b : Fin d) (hne : a ≠ b) (ψ : Fock d) :
    removal a (creation b ψ) + creation b (removal a ψ) = 0 := by
  funext S
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp [creation, removal, ha, hb, hne]
  · simp [creation, removal, ha, hb, hne]
  · simp only [Pi.add_apply, Pi.zero_apply, removal, creation, ha, hb,
      if_false, if_true, Finset.mem_insert, Finset.mem_erase, hne, hne.symm,
      false_or, true_and, and_false, not_false_eq_true]
    rw [occSign_insert b a S ha, occSign_erase a b S hb,
      Finset.erase_insert_of_ne hne]
    rcases lt_or_gt_of_ne hne with hab | hba
    · simp [hab, not_lt_of_ge hab.le, hne, hne.symm]
      ring
    · simp [hba, not_lt_of_ge hba.le, hne, hne.symm]
      ring
  · simp [creation, removal, ha, hb, hne.symm]

/-- The anticommutator of distinct creators is zero. -/
theorem car_creation_distinct {d : ℕ} (a b : Fin d) (hne : a ≠ b) (ψ : Fock d) :
    creation a (creation b ψ) + creation b (creation a ψ) = 0 := by
  funext S
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp only [Pi.add_apply, Pi.zero_apply, creation, ha, hb, if_true,
      Finset.mem_erase, hne, hne.symm, not_false_eq_true, true_and]
    have he : (S.erase a).erase b = (S.erase b).erase a := by
      ext i
      simp only [Finset.mem_erase]
      tauto
    rw [occSign_erase b a S ha, occSign_erase a b S hb, he]
    rcases lt_or_gt_of_ne hne with hab | hba
    · simp [hab, not_lt_of_ge hab.le, hne, hne.symm]
      ring
    · simp [hba, not_lt_of_ge hba.le, hne, hne.symm]
      ring
  · simp [creation, ha, hb, hne, hne.symm]
  · simp [creation, ha, hb, hne, hne.symm]
  · simp [creation, ha, hb]

/-- The anticommutator of distinct removals is zero. -/
theorem car_removal_distinct {d : ℕ} (a b : Fin d) (hne : a ≠ b) (ψ : Fock d) :
    removal a (removal b ψ) + removal b (removal a ψ) = 0 := by
  funext S
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp [removal, ha, hb]
  · simp [removal, ha, hb, hne, hne.symm]
  · simp [removal, ha, hb, hne, hne.symm]
  · simp only [Pi.add_apply, Pi.zero_apply, removal, ha, hb, if_false,
      Finset.mem_insert, hne, hne.symm, false_or]
    rw [occSign_insert b a S ha, occSign_insert a b S hb,
      Finset.insert_comm b a S]
    rcases lt_or_gt_of_ne hne with hab | hba
    · simp [hab, not_lt_of_ge hab.le, hne, hne.symm]
      ring
    · simp [hba, not_lt_of_ge hba.le, hne, hne.symm]
      ring

#print axioms car_diagonal
#print axioms car_mixed_distinct
#print axioms car_creation_distinct
#print axioms car_removal_distinct
#print axioms creation_nilpotent
#print axioms removal_nilpotent
end YangEvenCuts
