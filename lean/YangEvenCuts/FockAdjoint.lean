import YangEvenCuts.FockCAR

/-! Adjoint relation of the coordinate Fock operators. The proof reindexes
the exact finite occupation subsets by a toggle involution. -/
namespace YangEvenCuts
open scoped BigOperators

noncomputable def fockInner {d : ℕ} (x y : Fock d) : ℂ :=
  ∑ S, star (x S) * y S

def toggle {d : ℕ} (a : Fin d) (S : Finset (Fin d)) : Finset (Fin d) :=
  if a ∈ S then S.erase a else insert a S

theorem toggle_involutive {d : ℕ} (a : Fin d) : Function.Involutive (toggle a) := by
  intro S
  by_cases h : a ∈ S
  · simp [toggle,h,Finset.insert_erase h]
  · simp [toggle,h,Finset.erase_insert h]

def toggleEquiv {d : ℕ} (a : Fin d) : Finset (Fin d) ≃ Finset (Fin d) :=
  (toggle_involutive a).toPerm _

/-- Exact adjointness in the inner product linear in its second argument. -/
theorem creation_adjoint {d : ℕ} (a : Fin d) (x y : Fock d) :
    fockInner (creation a x) y = fockInner x (removal a y) := by
  classical
  unfold fockInner
  apply Fintype.sum_equiv (toggleEquiv a)
  intro S
  change star (creation a x S) * y S =
    star (x (toggle a S)) * removal a y (toggle a S)
  by_cases h : a ∈ S
  · simp [creation, removal, toggle, h, occSign_erase_self, Finset.insert_erase h,
      star_mul, occSign_star, mul_assoc, mul_left_comm, mul_comm]
  · simp [creation, removal, toggle, h]

theorem fockInner_conj_symm {d : ℕ} (x y : Fock d) :
    star (fockInner x y) = fockInner y x := by
  unfold fockInner
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro S _
  simp [star_mul]

theorem removal_adjoint {d : ℕ} (a : Fin d) (x y : Fock d) :
    fockInner (removal a x) y = fockInner x (creation a y) := by
  have h := congrArg star (creation_adjoint a y x)
  simpa only [fockInner_conj_symm] using h.symm

#print axioms creation_adjoint
#print axioms removal_adjoint
end YangEvenCuts
