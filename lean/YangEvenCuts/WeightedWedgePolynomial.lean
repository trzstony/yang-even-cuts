import YangEvenCuts.EvenFockPieces
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace YangEvenCuts
open scoped BigOperators

theorem weightedWedge_piece_bound {d:ℕ} (u v:Fin d→ℝ) (x y:Reused.Fk (Fin d))
    (hu:∀ i,0<u i) (hv:∀ i,0<v i) (hy:IsEvenFock y) (k l:PieceIndex d) :
    ‖wedgeFock (fockD (fun i=>weightedA (u i) (v i)) (realGradePiece x k))
      (fockD (fun i=>weightedB (u i) (v i)) (realGradePiece y l))‖≤
      Real.sqrt (∏ i:Fin d,dilationG (u i))*‖realGradePiece x k‖*‖realGradePiece y l‖ := by
  by_cases he:Even l.1.val
  · apply le_of_sq_le_sq
    · rw [mul_pow,mul_pow,Real.sq_sqrt (Finset.prod_nonneg (fun i _=>(dilationG_pos (u i)).le))]
      exact weightedWedge_real_homogeneous u v _ _ k.1.val l.1.val hu hv
        (realGradePiece_real x k) (realGradePiece_real y l)
        (realGradePiece_support x k) (realGradePiece_support y l) he
    · positivity
  · rw [realGradePiece_odd_zero y hy l he,LinearMap.map_zero,wedgeFock_zero_right,norm_zero,mul_zero]

theorem piece_norm_sum_bound {d:ℕ} (x:Reused.Fk (Fin d)) :
    (∑ k:PieceIndex d,‖realGradePiece x k‖)^2≤(2*(d+1):ℝ)*‖x‖^2 := by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) (Finset.univ :Finset (PieceIndex d))
    (fun _=>1) (fun k=>‖realGradePiece x k‖)
  simpa [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,realGradePiece_sum_normSq,mul_comm,mul_left_comm,mul_assoc] using h

/-- Polynomial-loss version for arbitrary complex sums of even forms.
The following tensor-power step will remove the dimension loss. -/
theorem weightedWedge_even_polynomial {d:ℕ} (u v:Fin d→ℝ) (x y:Reused.Fk (Fin d))
    (hu:∀ i,0<u i) (hv:∀ i,0<v i) (hy:IsEvenFock y) :
    ‖wedgeFock (fockD (fun i=>weightedA (u i) (v i)) x)
      (fockD (fun i=>weightedB (u i) (v i)) y)‖^2≤
      (4*(d+1)^2:ℝ)*(∏ i:Fin d,dilationG (u i))*‖x‖^2*‖y‖^2 := by
  let G:ℝ:=∏ i:Fin d,dilationG (u i)
  let X:=fun k:PieceIndex d=>fockD (fun i=>weightedA (u i) (v i)) (realGradePiece x k)
  let Y:=fun l:PieceIndex d=>fockD (fun i=>weightedB (u i) (v i)) (realGradePiece y l)
  have hG:0≤G:=Finset.prod_nonneg (fun i _=>(dilationG_pos (u i)).le)
  have he : wedgeFock (fockD (fun i=>weightedA (u i) (v i)) x)
      (fockD (fun i=>weightedB (u i) (v i)) y)=
      ∑ k:PieceIndex d,∑ l:PieceIndex d,(piecePhase k.2*piecePhase l.2) • wedgeFock (X k) (Y l) := by
    rw [← realGradePiece_decompose x,← realGradePiece_decompose y]
    simp only [map_sum,LinearMap.map_smul,wedgeFock_sum_left,wedgeFock_sum_right,
      wedgeFock_smul_left,wedgeFock_smul_right,Finset.smul_sum,smul_smul,X,Y]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    rw [mul_comm]
  have h₁ : ‖wedgeFock (fockD (fun i=>weightedA (u i) (v i)) x)
      (fockD (fun i=>weightedB (u i) (v i)) y)‖≤
      Real.sqrt G*(∑ k:PieceIndex d,‖realGradePiece x k‖)*(∑ l:PieceIndex d,‖realGradePiece y l‖) := by
    rw [he]
    calc
      _ ≤ ∑ k:PieceIndex d,‖∑ l:PieceIndex d,(piecePhase k.2*piecePhase l.2) • wedgeFock (X k) (Y l)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ k:PieceIndex d,∑ l:PieceIndex d,‖(piecePhase k.2*piecePhase l.2) • wedgeFock (X k) (Y l)‖ :=
        Finset.sum_le_sum (fun k _=>norm_sum_le _ _)
      _ ≤ ∑ k:PieceIndex d,∑ l:PieceIndex d,Real.sqrt G*‖realGradePiece x k‖*‖realGradePiece y l‖ := by
        apply Finset.sum_le_sum
        intro k hk
        apply Finset.sum_le_sum
        intro l hl
        rw [norm_smul,norm_mul,piecePhase_norm,piecePhase_norm,one_mul,one_mul]
        exact weightedWedge_piece_bound u v x y hu hv hy k l
      _ = _ := by
        simp only [Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hG] at h₂
  calc
    _ ≤ G*(∑ k:PieceIndex d,‖realGradePiece x k‖)^2*(∑ l:PieceIndex d,‖realGradePiece y l‖)^2 := h₂
    _ ≤ G*((2*(d+1):ℝ)*‖x‖^2)*((2*(d+1):ℝ)*‖y‖^2) := by gcongr <;> apply piece_norm_sum_bound
    _ = _ := by unfold G; ring

end YangEvenCuts
