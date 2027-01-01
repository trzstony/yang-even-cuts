import YangEvenCuts.SkewExterior
import Mathlib.Data.Matrix.Basis

/-! Convert the complete skew normal form back into genuine exterior
wedges in a single orthonormal frame. -/
namespace YangEvenCuts
open scoped Matrix BigOperators

def planeIndex : (n : ℕ) → Fin n → Fin 2 → PairIdx n
  | 0,p,_ => Fin.elim0 p
  | n+1,p,j => Fin.cases (Sum.inl j) (fun p => Sum.inr (planeIndex n p j)) p

theorem planeIndex_val (n : ℕ) (p : Fin n) (j : Fin 2) :
    ((pairIdxEquiv n) (planeIndex n p j)).val = 2*p.val+j.val := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    refine Fin.cases ?_ (fun q => ?_) p
    · simp [planeIndex,pairIdxEquiv]
    · simp [planeIndex,pairIdxEquiv,Fin.val_succ,ih]
      omega

theorem planeIndex_even (n : ℕ) (p : Fin n) :
    pairIdxEquiv n (planeIndex n p 0) = evenCoord p := by
  apply Fin.ext
  rw [planeIndex_val]
  rfl

theorem planeIndex_odd (n : ℕ) (p : Fin n) :
    pairIdxEquiv n (planeIndex n p 1) = oddCoord p := by
  apply Fin.ext
  rw [planeIndex_val]
  rfl

theorem skewBlocks_as_sum (n : ℕ) (b : Fin n → ℝ) :
    skewBlocks n b =
      ∑ p, (Matrix.single (planeIndex n p 0) (planeIndex n p 1) (b p : ℂ) -
        Matrix.single (planeIndex n p 1) (planeIndex n p 0) (b p : ℂ)) := by
  induction n with
  | zero => simp [skewBlocks]
  | succ n ih =>
    ext i j
    rw [Matrix.sum_apply,Fin.sum_univ_succ]
    simp only [skewBlocks,planeIndex,Fin.cases_zero,Fin.cases_succ,Matrix.sub_apply,Matrix.single]
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i <;> fin_cases j <;> simp [skewPlane]
    · simp
    · simp
    · have he := congrFun (congrFun (ih (fun p => b p.succ)) i) j
      simpa [Matrix.sum_apply,Matrix.single] using he

theorem matrix_mul_single_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (p q i j : ι) (c : ℂ) :
    (U * Matrix.single p q c * Uᵀ) i j = U i p * c * U j q := by
  rw [Matrix.mul_apply,Finset.sum_eq_single q]
  · rw [Matrix.mul_single_apply_same,Matrix.transpose_apply]
  · intro r _ hr
    simp [Matrix.mul_apply,Matrix.single,hr.symm]
  · simp

theorem reconstruct_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V B : Matrix ι ι ℂ) (hU : U*Uᴴ=1) (h : U*V*Uᵀ=B) :
    V = Uᴴ * B * Uᴴᵀ := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hU'' : Uᵀ * Uᴴᵀ = 1 := by
    rw [← Matrix.transpose_mul,hU',Matrix.transpose_one]
  rw [← h]
  calc
    V = (Uᴴ * U)*V*(Uᵀ*Uᴴᵀ) := by rw [hU',hU'',Matrix.one_mul,Matrix.mul_one]
    _ = _ := by simp [Matrix.mul_assoc]

/-- Normal form in the actual degree-one determinant coordinates. -/
theorem twoForm_frame (n : ℕ) (w : Form (2*n) 2) :
    ∃ (e : Frame (2*n)) (b : Fin n → ℝ), (∀ p, 0 ≤ b p) ∧
    ∀ I, w I = ∑ p : Fin n, (b p : ℂ) *
      wedge (e.vec (evenCoord p)) (e.vec (oddCoord p)) I := by
  classical
  let d := pairIdxEquiv n
  let V : Matrix (PairIdx n) (PairIdx n) ℂ := fun i j => skewOfForm w (d i) (d j)
  have hV : ∀ i j, V i j = -V j i := fun i j => skewOfForm_antisymm w _ _
  obtain ⟨U,b,hU,hb,hn⟩ := skewNormalForm n V hV
  let e : Frame (2*n) :=
    { vec := fun i I => Uᴴ (d.symm ((singletonEquiv (2*n)).symm I)) (d.symm i)
      orthonormal := by
        intro i j
        unfold inner
        rw [← (singletonEquiv (2*n)).sum_comp,← d.sum_comp]
        have h := congrFun (congrFun hU (d.symm i)) (d.symm j)
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        simp only [Equiv.symm_apply_apply]
        change (∑ a : PairIdx n, star (Uᴴ a (d.symm i)) * Uᴴ a (d.symm j)) = _
        simp only [Matrix.conjTranspose_apply,star_star]
        rw [show (if i=j then (1:ℂ) else 0) = if d.symm i = d.symm j then 1 else 0 by simp]
        simpa [Matrix.conjTranspose_apply] using h }
  refine ⟨e,b,hb,?_⟩
  have hr := reconstruct_skew U V (skewBlocks n b) hU hn
  have heq : w = fun I => ∑ p, (b p : ℂ) *
      wedge (e.vec (evenCoord p)) (e.vec (oddCoord p)) I := by
    apply skewOfForm_injective
    rw [skewOfForm_sum]
    ext i j
    have h := congrFun (congrFun hr (d.symm i)) (d.symm j)
    simp only [V,Equiv.apply_symm_apply] at h
    rw [skewBlocks_as_sum,Finset.mul_sum,Finset.sum_mul,Matrix.sum_apply] at h
    rw [h,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro p _
    rw [skewOfForm_smul, Matrix.smul_apply,smul_eq_mul,skewOfForm_wedge_one_one,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,
      matrix_mul_single_transpose,matrix_mul_single_transpose]
    have h0 : d.symm (evenCoord p) = planeIndex n p 0 := by rw [← planeIndex_even]; simp [d]
    have h1 : d.symm (oddCoord p) = planeIndex n p 1 := by rw [← planeIndex_odd]; simp [d]
    have hv (a i : Fin (2*n)) : e.vec a (singletonIndex i) =
        Uᴴ (d.symm i) (d.symm a) := by
      change Uᴴ (d.symm ((singletonEquiv (2*n)).symm (singletonIndex i))) (d.symm a) = _
      rw [show (singletonEquiv (2*n)).symm (singletonIndex i) = i from
        (singletonEquiv (2*n)).symm_apply_apply i]
    simp only [hv,h0,h1]
    ring
  intro I
  exact congrFun heq I

#print axioms twoForm_frame
end YangEvenCuts
