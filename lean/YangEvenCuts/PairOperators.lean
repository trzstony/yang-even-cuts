import YangEvenCuts.FockAdjoint

/-! Single-plane pair operators and the exact diagonal commutator which
begins the concentration argument in §4 (after choosing a pair frame). -/
namespace YangEvenCuts

noncomputable def pairCreation {d : ℕ} (a b : Fin d) (x : Fock d) : Fock d :=
  creation a (creation b x)

noncomputable def pairRemoval {d : ℕ} (a b : Fin d) (x : Fock d) : Fock d :=
  removal b (removal a x)

theorem pairCreation_adjoint {d : ℕ} (a b : Fin d) (x y : Fock d) :
    fockInner (pairCreation a b x) y = fockInner x (pairRemoval a b y) := by
  unfold pairCreation pairRemoval
  rw [creation_adjoint, creation_adjoint]

theorem single_occupation {d : ℕ} (a : Fin d) (x : Fock d) (S : Finset (Fin d)) :
    creation a (removal a x) S = if a ∈ S then x S else 0 := by
  by_cases ha : a ∈ S
  · simp [creation, removal, ha, occSign_erase_self, Finset.insert_erase ha,
      ← mul_assoc, occSign_sq]
  · simp [creation, ha]

theorem single_vacancy {d : ℕ} (a : Fin d) (x : Fock d) (S : Finset (Fin d)) :
    removal a (creation a x) S = if a ∈ S then 0 else x S := by
  by_cases ha : a ∈ S
  · simp [removal,ha]
  · simp [creation, removal, ha, occSign_insert_self, Finset.erase_insert ha,
      ← mul_assoc, occSign_sq]

/-- Lower then raise on a fully occupied pair, and zero otherwise. -/
theorem pair_full {d : ℕ} (a b : Fin d) (hne : a ≠ b) (x : Fock d) (S : Finset (Fin d)) :
    pairCreation a b (pairRemoval a b x) S =
      if a ∈ S ∧ b ∈ S then x S else 0 := by
  unfold pairCreation pairRemoval
  -- The inner creator and remover cancel to the occupation projector.
  by_cases ha : a ∈ S
  · rw [show creation a (creation b (removal b (removal a x))) S =
        occSign a S * creation b (removal b (removal a x)) (S.erase a) by simp [creation,ha]]
    rw [single_occupation]
    by_cases hb : b ∈ S
    · simp [ha,hb,hne.symm,removal,Finset.insert_erase ha,occSign_erase_self,
        ← mul_assoc,occSign_sq]
    · simp [ha,hb,hne.symm]
  · simp [creation,ha]

/-- Raise then lower on an empty pair, and zero otherwise. -/
theorem pair_empty {d : ℕ} (a b : Fin d) (hne : a ≠ b) (x : Fock d) (S : Finset (Fin d)) :
    pairRemoval a b (pairCreation a b x) S =
      if a ∉ S ∧ b ∉ S then x S else 0 := by
  unfold pairCreation pairRemoval
  by_cases hb : b ∈ S
  · simp [removal,hb]
  · rw [show removal b (removal a (creation a (creation b x))) S =
        occSign b S * removal a (creation a (creation b x)) (insert b S) by simp [removal,hb]]
    rw [single_vacancy]
    by_cases ha : a ∈ S
    · simp [ha,hb,hne]
    · simp [ha,hb,hne,creation,Finset.erase_insert hb,occSign_insert_self,
        ← mul_assoc,occSign_sq]

/-- Exact commutator [A,A*] for one pair is 1-N_a-N_b at each occupation
configuration. (The weights and sum over disjoint planes are separate.) -/
theorem pair_commutator_diagonal {d : ℕ} (a b : Fin d) (hne : a ≠ b)
    (x : Fock d) (S : Finset (Fin d)) :
    pairRemoval a b (pairCreation a b x) S -
      pairCreation a b (pairRemoval a b x) S =
      (1 - (if a ∈ S then (1 : ℂ) else 0) - (if b ∈ S then (1 : ℂ) else 0))*x S := by
  rw [pair_full _ _ hne, pair_empty _ _ hne]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha,hb]

#print axioms pair_commutator_diagonal
#print axioms pairCreation_adjoint
end YangEvenCuts
