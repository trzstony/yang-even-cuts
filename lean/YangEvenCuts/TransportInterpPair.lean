import YangEvenCuts.TransportInterpolationLipschitz
namespace YangEvenCuts
open scoped Topology
theorem transportInterp2_lipschitzWith (m n:ℤ) (F:ℤ→ℤ→ℂ) (A:NNReal)
    (h:∀ i j,‖F i j‖≤(A:ℝ)):
    LipschitzWith (4*A) (fun p:ℝ×ℝ=>transportInterp2 m n F p.1 p.2):=by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [dist_eq_norm,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  have h₁:=transportInterp2_lip m n F A A.coe_nonneg h p.1 q.1 p.2 q.2
  calc
    _≤2*(A:ℝ)*(|p.1-q.1|+|p.2-q.2|):=h₁
    _≤2*(A:ℝ)*(max |p.1-q.1| |p.2-q.2|+max |p.1-q.1| |p.2-q.2|):=
      mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) (by positivity)
    _=_:=by push_cast; ring
end YangEvenCuts
