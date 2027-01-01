import YangEvenCuts.InverseMode
import YangEvenCuts.FrameOneBodyEigen
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def inverseOneBodyGram (x:PlaneFock n):Matrix (Fin (2*n)) (Fin (2*n)) ℂ :=
  fun i j=>⟪Reused.ann j x,Reused.ann i x⟫_ℂ

theorem inverseOneBodyGram_hermitian (x:PlaneFock n):(inverseOneBodyGram x).IsHermitian:=by
  ext i j
  change star (⟪Reused.ann i x,Reused.ann j x⟫_ℂ)=⟪Reused.ann j x,Reused.ann i x⟫_ℂ
  exact inner_conj_symm _ _

theorem inverseGram_frame_diagonal (x:PlaneFock n) (i j:Fin (2*n)) (hij:i≠j):
    ⟪frameAnn (hermitianFrame (inverseOneBodyGram_hermitian x)) i x,
      frameAnn (hermitianFrame (inverseOneBodyGram_hermitian x)) j x⟫_ℂ=0:=by
  let e:=hermitianFrame (inverseOneBodyGram_hermitian x)
  change ⟪frameAnn e i x,frameAnn e j x⟫_ℂ=0
  unfold frameAnn
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,inner_sum,inner_smul_left,inner_smul_right,starRingEnd_apply,star_star]
  calc
    _ = ∑ l:Fin (2*n),star (e.vec j (singletonIndex l)) *
        (∑ k:Fin (2*n),inverseOneBodyGram x l k * e.vec i (singletonIndex k)) :=by
      apply Finset.sum_congr rfl
      intro l hl
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      unfold inverseOneBodyGram
      ring
    _ = _ :=by
      simp_rw [show ∀ l:Fin (2*n), (∑ k:Fin (2*n),inverseOneBodyGram x l k * e.vec i (singletonIndex k))=
        ((inverseOneBodyGram_hermitian x).eigenvalues i:ℂ)*e.vec i (singletonIndex l) from hermitianFrame_eigen (inverseOneBodyGram_hermitian x) i]
      simp_rw [←mul_assoc,mul_comm (star (e.vec j (singletonIndex _))) (((inverseOneBodyGram_hermitian x).eigenvalues i:ℂ)),mul_assoc,←Finset.mul_sum]
      rw [frameCoord_inner,if_neg hij.symm,mul_zero]

theorem inverseOrbit_diagonal_max (f:PlaneFock n) (z:ℝ) (hz:0<z):
    ∃ x∈inverseOrbit f,‖inverseDamp z x‖^2=inverseP f z ∧
      (‖inverseM 1 (inverseDamp z x)‖^2 ≤ inverseP f z * inverseDegreeMean (inverseDamp z x) / 2) := by
  obtain ⟨y,hy,hm⟩:=inverseP_attained f z
  let e:=hermitianFrame (inverseOneBodyGram_hermitian (inverseDamp z y))
  let x:=frameExteriorMap (inverseModeFrame e) y
  have hx:x∈inverseOrbit f:=inverseOrbit_step f y _ (InverseOrbitGenerator.mode _) hy
  have hxy:frameExteriorMap e x=y:=inverseModeFrame_inverse e y
  have ht:frameExteriorMap e (inverseDamp z x)=inverseDamp z y:=by rw [←inverseMode_damp,hxy]
  have hmax:‖inverseDamp z x‖^2=inverseP f z:=by rw [←frameExteriorMap_norm e (inverseDamp z x),ht,hm]
  refine ⟨x,hx,hmax,?_⟩
  rw [←hmax]
  apply inverseM1_bound
  · exact inverseOrbit_pair_block_stationarity f x z hz hx hmax
  · intro i j hij
    rw [←frameExteriorMap_inner e,frameExteriorMap_ann,frameExteriorMap_ann,ht]
    exact inverseGram_frame_diagonal _ i j hij
  · exact inverseOrbit_toggle_stationarity f x z hz hx hmax

end YangEvenCuts
