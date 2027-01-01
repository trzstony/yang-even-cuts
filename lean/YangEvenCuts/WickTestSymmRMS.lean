import YangEvenCuts.FrameOneBodyExp
import YangEvenCuts.WickTestTail
import YangEvenCuts.MajoranaPowerJensen

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

noncomputable def centeredSymmTest (A:EndOp E) (α c:ℝ) : EndOp E :=
  ((Real.exp (-α*c):ℝ):ℂ) •
    (NormedSpace.exp ((α:ℂ) • A.toContinuousLinearMap):E→L[ℂ] E).toLinearMap

theorem centeredSymmTest_eigen (A:EndOp E) (x:E) (lam:ℝ) (h:A x=(lam:ℂ) • x) (α c:ℝ) :
    centeredSymmTest A α c x=((Real.exp (α*(lam-c)):ℝ):ℂ) • x := by
  unfold centeredSymmTest
  rw [LinearMap.smul_apply,ContinuousLinearMap.coe_coe]
  have he:((α:ℂ) • A.toContinuousLinearMap) x=((α*lam:ℝ):ℂ) • x:=by
    rw [ContinuousLinearMap.smul_apply]
    change (α:ℂ) • A x=_
    rw [h,smul_smul,Complex.ofReal_mul]
  rw [clm_exp_eigen _ _ _ he,←Complex.ofReal_exp,smul_smul,←Complex.ofReal_mul,←Real.exp_add]
  congr 2
  ring

theorem centeredSymmTest_repr (A:EndOp E) (hA:A.IsSymmetric) (x:E) (α c:ℝ)
    (i:Fin (Module.finrank ℂ E)) :
    (hA.eigenvectorBasis rfl).repr (centeredSymmTest A α c x) i =
      ((Real.exp (α*(hA.eigenvalues rfl i-c)):ℝ):ℂ)*(hA.eigenvectorBasis rfl).repr x i := by
  let b:=hA.eigenvectorBasis rfl
  conv_lhs => rw [←b.sum_repr x]
  simp only [map_sum,map_smul,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · have he:=centeredSymmTest_eigen A (b i) (hA.eigenvalues rfl i) (hA.apply_eigenvectorBasis rfl i) α c
    rw [he]
    simp only [map_smul,PiLp.smul_apply,smul_eq_mul]
    change (b.repr x i)*(((Real.exp (α*(hA.eigenvalues rfl i-c)):ℝ):ℂ)*(b.repr (b i) i))=_
    rw [b.repr_self,PiLp.single_apply,if_pos rfl,mul_one,mul_comm]
  · intro j _ hj
    have he:=centeredSymmTest_eigen A (b j) (hA.eigenvalues rfl j) (hA.apply_eigenvectorBasis rfl j) α c
    rw [he]
    simp only [map_smul,PiLp.smul_apply,smul_eq_mul]
    change (b.repr x j)*(((Real.exp (α*(hA.eigenvalues rfl j-c)):ℝ):ℂ)*(b.repr (b j) i))=0
    rw [b.repr_self,PiLp.single_apply,if_neg (Ne.symm hj),mul_zero,mul_zero]
  · simp

theorem centeredSymmTest_norm_sq (A:EndOp E) (hA:A.IsSymmetric) (x:E) (α c:ℝ) :
    ‖centeredSymmTest A α c x‖^2=
      expMoment (fun i=>‖(hA.eigenvectorBasis rfl).repr x i‖^2)
        (fun i=>hA.eigenvalues rfl i-c) (2*α) := by
  rw [←(hA.eigenvectorBasis rfl).repr.norm_map (centeredSymmTest A α c x),EuclideanSpace.norm_sq_eq]
  unfold expMoment
  apply Finset.sum_congr rfl
  intro i _
  rw [centeredSymmTest_repr,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),←Real.exp_nat_mul]
  push_cast
  rw [show (2:ℝ)* (α*(hA.eigenvalues rfl i-c))=2*α*(hA.eigenvalues rfl i-c) by ring]
  ring

theorem centeredSymm_norm_sq (A:EndOp E) (hA:A.IsSymmetric) (x:E) (c:ℝ) :
    ‖A x-(c:ℂ) • x‖^2=∑ i,‖(hA.eigenvectorBasis rfl).repr x i‖^2*(hA.eigenvalues rfl i-c)^2 := by
  let b:=hA.eigenvectorBasis rfl
  rw [← b.repr.norm_map (A x-(c:ℂ) • x),EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,hA.eigenvectorBasis_apply_self_apply rfl]
  rw [←sub_mul]
  change ‖(((hA.eigenvalues rfl i:ℝ):ℂ)-(c:ℂ))*b.repr x i‖^2 = ‖b.repr x i‖^2*(hA.eigenvalues rfl i-c)^2
  rw [←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]

attribute [local irreducible] centeredSymmTest

theorem centeredSymmTest_rms (A:EndOp E) (hA:A.IsSymmetric) (x:E) (hx:‖x‖=1)
    (α L c:ℝ) (hα:0<α) (hL:1≤L)
    (h₁:‖centeredSymmTest A α c x‖≤Real.exp L)
    (h₂:‖centeredSymmTest A (-α) c x‖≤Real.exp L) :
    ‖A x-(c:ℂ) • x‖≤4*L/α := by
  have he₁:=pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have he₂:=pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  rw [centeredSymmTest_norm_sq A hA,←Real.exp_nat_mul] at he₁ he₂
  norm_num at he₁ he₂
  let p:=fun i=>‖(hA.eigenvectorBasis rfl).repr x i‖^2
  let v:=fun i=>hA.eigenvalues rfl i-c
  have hp:∀ i,0≤p i:=fun i=>sq_nonneg _
  have hn:∑ i,p i=1:=by
    unfold p
    rw [←EuclideanSpace.norm_sq_eq,(hA.eigenvectorBasis rfl).repr.norm_map,hx,one_pow]
  have hneg:expMoment p (fun i=>-v i) (2*α)=expMoment p v (2*(-α)):=by
    unfold expMoment
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    ring
  have h₂':expMoment p (fun i=>-v i) (2*α)≤Real.exp (2*L):=by
    rw [hneg]
    rw [mul_neg]
    exact he₂
  have hh:=absolute_second_of_expTests p v hp hn α L hα hL he₁ h₂'
  apply le_of_sq_le_sq _ (by positivity)
  rw [centeredSymm_norm_sq A hA]
  exact hh

end
end YangEvenCuts
