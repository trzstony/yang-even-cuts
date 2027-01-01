import YangEvenCuts.FrameOneBodyTrace
import YangEvenCuts.FrameOneBodyExp
import YangEvenCuts.FrameExteriorForms
import YangEvenCuts.WickStablePhysical
import YangEvenCuts.OneBodyMiddle

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n:ℕ}

theorem frame_sorted_sum (S:Finset (Fin (2*n))) (f:Fin (2*n)→ℝ) :
    (S.sort.map f).sum=∑ i∈S,f i := by
  have h:=congrArg (fun m:Multiset (Fin (2*n))=>(m.map f).sum) (Finset.sort_eq S (fun a b=>a≤b))
  exact h

noncomputable def frameDiagTest (θ:Fin (2*n)→ℝ) (α c:ℝ) (x:PlaneFock n) : PlaneFock n :=
  WithLp.toLp 2 fun S => ((Real.exp (α*((∑ i∈S,θ i)-c)):ℝ):ℂ)*x S

theorem frameDiagTest_apply (θ:Fin (2*n)→ℝ) (α c:ℝ) (x:PlaneFock n) (S:Finset (Fin (2*n))) :
    frameDiagTest θ α c x S=((Real.exp (α*((∑ i∈S,θ i)-c)):ℝ):ℂ)*x S:=rfl

theorem wickHTest_frameExteriorMap {H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ} (hH:H.IsHermitian)
    (α c:ℝ) (x:PlaneFock n) :
    wickHTest H α c (frameExteriorMap (hermitianFrame hH) x)=
      frameExteriorMap (hermitianFrame hH) (frameDiagTest hH.eigenvalues α c x) := by
  rw [frameExteriorMap_apply,frameExteriorMap_apply,map_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [map_smul,frameDiagTest_apply]
  unfold wickHTest
  rw [LinearMap.smul_apply,ContinuousLinearMap.coe_coe,physicalOneBody_exp_frameWord,frame_sorted_sum]
  rw [smul_smul,smul_smul,mul_assoc,←Complex.ofReal_mul,←Real.exp_add,
    show -α*c+α*(∑ i∈S,hH.eigenvalues i)=α*((∑ i∈S,hH.eigenvalues i)-c) by ring]
  congr 1
  exact mul_comm _ _

noncomputable def frameDiagForm {k:ℕ} (θ:Fin (2*n)→ℝ) (α c:ℝ) (x:Form (2*n) k) : Form (2*n) k :=
  fun I=>((Real.exp (α*((∑ i∈I.val,θ i)-c)):ℝ):ℂ)*x I

theorem frameDiagForm_embed {k:ℕ} (θ:Fin (2*n)→ℝ) (α c:ℝ) (x:Form (2*n) k) :
    frameDiagTest θ α c (gradeEmbed x)=gradeEmbed (frameDiagForm θ α c x) := by
  ext S
  rw [frameDiagTest_apply,gradeEmbed_at,gradeEmbed_at]
  by_cases hs:S.card=k
  · rw [dif_pos hs,dif_pos hs]; rfl
  · rw [dif_neg hs,dif_neg hs,mul_zero]

theorem frameDiagTest_norm_grade {k:ℕ} (θ:Fin (2*n)→ℝ) (α a:ℝ) (x:HilbertForm (2*n) k) :
    ‖frameDiagTest θ α (a*∑ i,θ i) (gradeEmbed (WithLp.ofLp x))‖^2=
      centeredOneBodyNormSq a (fun i=>α*θ i) x := by
  rw [frameDiagForm_embed,gradeEmbed_norm,centeredOneBodyNormSq_formula]
  unfold normSq
  apply Finset.sum_congr rfl
  intro I _
  unfold frameDiagForm
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,←Real.exp_nat_mul]
  congr 2
  push_cast
  rw [←Finset.mul_sum,←Finset.mul_sum]
  ring


end
end YangEvenCuts
