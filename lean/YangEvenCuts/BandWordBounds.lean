import YangEvenCuts.PairIterateBound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! §4 word bounds on a spectral band.  The algebraic movement of an
inserted J through a word is proved by induction, with the binomial
cost encoded by (b+2)^s. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]
abbrev EndOp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →ₗ[ℂ] E

noncomputable def alLetter (A : EndOp E) (u : Bool) : EndOp E :=
  if u then star A else A

noncomputable def alWord (A : EndOp E) : List Bool → EndOp E
  | [] => 1
  | u::w => alLetter A u * alWord A w

noncomputable def alJ (A : EndOp E) : EndOp E := opComm A (star A)

noncomputable def alIter (A : EndOp E) : List Bool → EndOp E
  | [] => alJ A
  | u::w => opComm (alLetter A u) (alIter A w)

noncomputable def alN (A : EndOp E) : EndOp E := star A * A

theorem alWord_append (A : EndOp E) (w v : List Bool) :
    alWord A (w++v) = alWord A w * alWord A v := by
  induction w with
  | nil => simp [alWord]
  | cons u w ih => simp [alWord,ih,mul_assoc]

theorem alWord_single (A : EndOp E) (u : Bool) : alWord A [u] = alLetter A u := by
  simp [alWord]

theorem alN_letter (A : EndOp E) (u : Bool) :
    opComm (alN A) (alLetter A u) =
      if u then alLetter A u * alJ A else -(alJ A * alLetter A u) := by
  cases u <;> simp [alN,alJ,alLetter,opComm] <;> noncomm_ring

theorem opComm_word_append (A N : EndOp E) (w v : List Bool) :
    opComm N (alWord A (w++v)) =
      opComm N (alWord A w) * alWord A v + alWord A w * opComm N (alWord A v) := by
  rw [alWord_append,opComm_product_right]

/-- Move one bounded iterate left through an arbitrary prefix. All short
pure word estimates are applied only to the original fixed input. -/
theorem move_iter_left (A : EndOp E) (x : E) (b : ℝ) (s : ℕ)
    (hb : 0 ≤ b)
    (hIter : ∀ v : List Bool, ∀ y : E, ‖alIter A v y‖ ≤ 2^v.length * ‖y‖)
    (hWord : ∀ w : List Bool, w.length ≤ s → ‖alWord A w x‖ ≤ b^w.length * ‖x‖)
    (w v z : List Bool) (hwz : w.length+z.length≤s) :
    ‖(alWord A w * alIter A v * alWord A z) x‖ ≤
      2^v.length * (b+2)^w.length * b^z.length * ‖x‖ := by
  induction w using List.reverseRecOn generalizing v z with
  | nil =>
    simp only [alWord,one_mul,List.length_nil,pow_zero,mul_one,zero_add] at *
    rw [mul_apply_eq_comp]
    exact (hIter v _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hWord z hwz) (by positivity))
  | append_singleton w u ih =>
    have hmul :
        alWord A (w++[u]) * alIter A v * alWord A z =
          (alWord A w * alIter A v * alWord A (u::z)) +
          (alWord A w * alIter A (u::v) * alWord A z) := by
      rw [alWord_append,alWord_single]
      simp only [alWord,alIter,opComm]
      noncomm_ring
    rw [hmul,LinearMap.add_apply]
    have h1 := ih v (u::z) (by simp [List.length_append] at hwz ⊢; omega)
    have h2 := ih (u::v) z (by simp only [List.length_append,List.length_singleton] at hwz; omega)
    refine (norm_add_le _ _).trans (add_le_add h1 h2 |>.trans ?_)
    simp only [List.length_append,List.length_singleton,List.length_nil,List.length_cons,pow_succ]
    ring_nf
    exact le_rfl

/-- Full sum cost of the single J insertions in [N,V]. -/
theorem word_comm_cost (A : EndOp E) (x : E) (b : ℝ) (s : ℕ)
    (hb : 0 ≤ b)
    (hIter : ∀ v : List Bool, ∀ y : E, ‖alIter A v y‖ ≤ 2^v.length * ‖y‖)
    (hWord : ∀ w : List Bool, w.length ≤ s → ‖alWord A w x‖ ≤ b^w.length * ‖x‖)
    (w v : List Bool) (hwv : w.length+v.length ≤ s) :
    ‖(alWord A w * opComm (alN A) (alWord A v)) x‖ ≤
      (v.length:ℝ) * (b+2)^(w.length+v.length) * ‖x‖ := by
  induction v generalizing w with
  | nil => simp [alWord,opComm]
  | cons u v ih =>
    have hsplit :
        alWord A w * opComm (alN A) (alWord A (u::v)) =
          alWord A w * opComm (alN A) (alLetter A u) * alWord A v +
          alWord A (w++[u]) * opComm (alN A) (alWord A v) := by
      rw [alWord,opComm_product_right,alWord_append,alWord_single]
      noncomm_ring
    rw [hsplit,LinearMap.add_apply]
    have hrest := ih (w++[u]) (by simp only [List.length_append,List.length_singleton,List.length_nil,List.length_cons] at *; omega)
    have hins : ‖(alWord A w * opComm (alN A) (alLetter A u) * alWord A v) x‖ ≤
        (b+2)^(w.length+(u::v).length)*‖x‖ := by
      rw [alN_letter]
      cases u
      · simp only [Bool.false_eq_true,if_false,mul_neg,neg_mul,LinearMap.neg_apply,norm_neg]
        have h := move_iter_left A x b s hb hIter hWord w [] (false::v) hwv
        simp only [alIter,List.length_nil,pow_zero,one_mul,alWord,mul_assoc] at h
        rw [← mul_assoc]
        -- bound b^(v+1) by (b+2)^(v+1)
        have hc : b^(false::v).length ≤ (b+2)^(false::v).length :=
          pow_le_pow_left₀ hb (by linarith) _
        calc
          _ ≤ (b+2)^w.length*b^(false::v).length*‖x‖ := by
            simpa [alWord,mul_assoc] using h
          _ ≤ _ := by
            rw [pow_add]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (norm_nonneg _)
      · simp only [if_true]
        have h := move_iter_left A x b s hb hIter hWord (w++[true]) [] v
          (by simp only [List.length_append,List.length_singleton,List.length_nil,List.length_cons] at *; omega)
        simp only [alIter,List.length_nil,pow_zero,one_mul,alWord_append,alWord_single] at h
        calc
          _ ≤ (b+2)^(w++[true]).length*b^v.length*‖x‖ := by simpa [mul_assoc] using h
          _ ≤ _ := by
            rw [show w.length+(true::v).length = (w++[true]).length+v.length by simp; omega,pow_add]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (by linarith) _) (by positivity)) (norm_nonneg _)
    refine (norm_add_le _ _).trans (add_le_add hins hrest |>.trans ?_)
    rw [show (w++[u]).length+v.length = w.length+(u::v).length by simp; omega]
    push_cast
    simp only [List.length_cons,Nat.cast_succ]
    ring_nf
    exact le_rfl

#print axioms move_iter_left
#print axioms word_comm_cost
end
end YangEvenCuts
