import YangEvenCuts.ReusedSingularPair
import Mathlib.Data.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-! Unitary skew-matrix congruence into orthogonal two-dimensional planes.
This is the complete induction on the complement, rather than only one
isolated singular pair.  The index is a recursively split finite space;
the explicit equivalence with Fin (2*n) is provided below. -/
namespace YangEvenCuts
open scoped Matrix BigOperators

@[reducible] def PairIdx : ℕ → Type
  | 0 => Fin 0
  | n+1 => Fin 2 ⊕ PairIdx n

instance pairIdxFintype (n : ℕ) : Fintype (PairIdx n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Fin 0))
  | succ n ih => exact inferInstanceAs (Fintype (Fin 2 ⊕ PairIdx n))

instance pairIdxDecidableEq (n : ℕ) : DecidableEq (PairIdx n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq (Fin 0))
  | succ n ih => exact inferInstanceAs (DecidableEq (Fin 2 ⊕ PairIdx n))

def pairIdxEquiv : (n : ℕ) → PairIdx n ≃ Fin (2*n)
  | 0 => Equiv.refl _
  | n+1 => ((Equiv.sumCongr (Equiv.refl (Fin 2)) (pairIdxEquiv n)).trans finSumFinEquiv).trans
      (finCongr (by omega))

noncomputable def skewPlane (b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i=0 ∧ j=1 then (b : ℂ) else if i=1 ∧ j=0 then -(b : ℂ) else 0

noncomputable def skewBlocks : (n : ℕ) → (Fin n → ℝ) → Matrix (PairIdx n) (PairIdx n) ℂ
  | 0, _ => 0
  | n+1,b => Matrix.fromBlocks (skewPlane (b 0)) 0 0 (skewBlocks n (fun i => b i.succ))

theorem skewBlocks_zero (n : ℕ) : skewBlocks n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Matrix.fromBlocks (skewPlane 0) 0 0 (skewBlocks n fun _ => 0) = 0
    rw [ih]
    have h : skewPlane 0 = 0 := by ext i j; simp [skewPlane, Matrix.zero_apply]
    rw [h]
    ext i j; rcases i with i|i <;> rcases j with j|j <;> rfl

theorem skew_rotate_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (hV : ∀ i j, V i j = -V j i) (hn : V ≠ 0)
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁) :
    ∃ (U : Matrix ι ι ℂ) (b : ℝ), 0 < b ∧ U * Uᴴ = 1 ∧
      (∀ p q, (U * V * Uᵀ) p q = -(U * V * Uᵀ) q p) ∧
      (∀ q, (U * V * Uᵀ) i₀ q = if q=i₁ then -(b:ℂ) else 0) ∧
      (∀ q, (U * V * Uᵀ) i₁ q = if q=i₀ then (b:ℂ) else 0) := by
  obtain ⟨U,b,hb,_,hrow,hsk,h0,h1⟩ :=
    Reused.exists_isolated_plane (V:=fun i j => V i j) hV hn i₀ i₁ hne
  let W : Matrix ι ι ℂ := fun i j => star (U i j)
  have hW : W * Wᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ p, star (U i p) * star (star (U j p))) = _
    simp only [star_star]
    calc
      (∑ p, star (U i p) * U j p) = ∑ p, U j p * (starRingEnd ℂ) (U i p) := by
        apply Finset.sum_congr rfl; intro p _; simp [Complex.star_def,mul_comm]
      _ = _ := by rw [hrow]; simp [eq_comm]
  have hrot (p q : ι) : (W * V * Wᵀ) p q = Reused.rot2 U (fun i j => V i j) p q := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Reused.rot2,W]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    rfl
  exact ⟨W,b,hb,hW,fun p q => by rw [hrot,hrot,hsk],fun q => by rw [hrot,h0],
    fun q => by rw [hrot,h1]⟩

theorem blockUnitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : U * Uᴴ = 1) :
    Matrix.fromBlocks (1 : Matrix m m ℂ) 0 0 U *
      (Matrix.fromBlocks (1 : Matrix m m ℂ) 0 0 U)ᴴ = 1 := by
  rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
  simp [hU,Matrix.fromBlocks_one]

theorem blockCongruence {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix n n ℂ) (B : Matrix m m ℂ) (V : Matrix n n ℂ) :
    Matrix.fromBlocks (1 : Matrix m m ℂ) 0 0 U * Matrix.fromBlocks B 0 0 V *
      (Matrix.fromBlocks (1 : Matrix m m ℂ) 0 0 U)ᵀ =
        Matrix.fromBlocks B 0 0 (U*V*Uᵀ) := by
  rw [Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  simp

set_option maxHeartbeats 1000000 in
/-- Full skew normal form with all singular weights nonnegative. -/
theorem skewNormalForm (n : ℕ) (V : Matrix (PairIdx n) (PairIdx n) ℂ)
    (hV : ∀ i j, V i j = - V j i) :
    ∃ (U : Matrix (PairIdx n) (PairIdx n) ℂ) (b : Fin n → ℝ),
    U * Uᴴ = 1 ∧ (∀ i, 0 ≤ b i) ∧ U * V * Uᵀ = skewBlocks n b := by
  induction n with
  | zero =>
    exact ⟨1,fun _ => 0,by simp,fun _ => le_rfl,by ext i j; exact Fin.elim0 i⟩
  | succ n ih =>
    by_cases hn : V = 0
    · exact ⟨1,fun _ => 0,by simp,fun _ => le_rfl,by rw [hn,skewBlocks_zero]; simp⟩
    let i₀ : PairIdx (n+1) := Sum.inl 1
    let i₁ : PairIdx (n+1) := Sum.inl 0
    have hne : i₀ ≠ i₁ := by change (Sum.inl (1 : Fin 2) : Fin 2 ⊕ PairIdx n) ≠ Sum.inl 0; simp
    obtain ⟨U,b,hb,hU,hsk,h0,h1⟩ := skew_rotate_one V hV hn i₀ i₁ hne
    let W := U * V * Uᵀ
    let V' : Matrix (PairIdx n) (PairIdx n) ℂ := fun i j => W (Sum.inr i) (Sum.inr j)
    have hV' : ∀ i j, V' i j = - V' j i := fun i j => hsk _ _
    have hrow0 (q : PairIdx (n+1)) : W (Sum.inl 0) q =
      if q = Sum.inl 1 then (b : ℂ) else 0 := h1 q
    have hrow1 (q : PairIdx (n+1)) : W (Sum.inl 1) q =
      if q = Sum.inl 0 then -(b : ℂ) else 0 := h0 q
    have hblock : W = Matrix.fromBlocks (skewPlane b) 0 0 V' := by
      apply Matrix.ext
      intro i j
      rcases i with i|i <;> rcases j with j|j
      · fin_cases i <;> fin_cases j <;> simp [hrow0,hrow1,skewPlane]
      · fin_cases i <;> simp [hrow0,hrow1]
      · change W (Sum.inr i) (Sum.inl j) = 0
        rw [show W (Sum.inr i) (Sum.inl j) = - W (Sum.inl j) (Sum.inr i) from hsk _ _]
        fin_cases j <;> simp [hrow0,hrow1]
      · rfl
    obtain ⟨U',b',hU',hb',he⟩ := ih V' hV'
    let L : Matrix (PairIdx (n+1)) (PairIdx (n+1)) ℂ :=
      Matrix.fromBlocks 1 0 0 U'
    let c : Fin (n+1) → ℝ := Fin.cons b b'
    refine ⟨L*U,c,?_,?_,?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul]
      exact blockUnitary U' hU'
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hb.le
      · exact hb' j
    · rw [Matrix.transpose_mul]
      have hrot : (L*U)*V*(Uᵀ*Lᵀ) = L*W*Lᵀ := by simp [W,Matrix.mul_assoc]
      rw [hrot,hblock]
      change Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 U' *
        Matrix.fromBlocks (skewPlane b) 0 0 V' *
        (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 U')ᵀ =
        skewBlocks (n+1) c
      rw [blockCongruence,he]
      rfl

#print axioms skewNormalForm
end YangEvenCuts
