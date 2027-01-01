import YangEvenCuts.InverseWindowEndpoint
namespace YangEvenCuts
open scoped InnerProductSpace
open Set
set_option maxHeartbeats 500000
variable {n:ℕ}

abbrev InverseCLM (n:ℕ):=PlaneFock n→L[ℂ] PlaneFock n

theorem inverseMode_star (e:Frame (2*n)):star (frameExteriorMap e)=frameExteriorMap (inverseModeFrame e):=by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left]
  rw [←frameExteriorMap_inner e (frameExteriorMap (inverseModeFrame e) x) y,inverseModeFrame_inverse]

theorem inverse_generalRotation_star (C:EndOp (PlaneFock n)) (t:ℝ):
    star (generalRotation C (Real.cos t) (Real.sin t))=generalRotation C (Real.cos (-t)) (Real.sin (-t)):=by
  rw [Real.cos_neg,Real.sin_neg]
  unfold generalRotation
  simp only [star_add,star_one,star_smul,star_mul,star_star,star_sub,Complex.ofReal_neg,neg_smul]
  rw [show star ((Real.cos t-1:ℝ):ℂ)=((Real.cos t-1:ℝ):ℂ) from Complex.conj_ofReal _,
    show star (Real.sin t:ℂ)=(Real.sin t:ℂ) from Complex.conj_ofReal _,show star C-C= -(C-star C) by abel,smul_neg]

theorem inversePlane_star (i j:Fin (2*n)) (ζ:ℂ) (t:ℝ):
    star (inversePairRotation i j ζ t)=inversePairRotation i j ζ (-t):=
  inverse_generalRotation_star _ t

theorem inverseGenerator_star (A:EndOp (PlaneFock n)) (hA:InverseOrbitGenerator n A):
    InverseOrbitGenerator n (star A):=by
  cases hA with
  | mode e=>rw [inverseMode_star]; exact InverseOrbitGenerator.mode _
  | toggle i=>rw [majoranaPlus_star]; exact InverseOrbitGenerator.toggle _
  | plane i j hij ζ hζ t=>rw [inversePlane_star]; exact InverseOrbitGenerator.plane _ _ hij _ hζ _

noncomputable def inverseOperatorMonoid (n:ℕ):Submonoid (InverseCLM n):=
  Submonoid.closure {A|∃ B:EndOp (PlaneFock n),InverseOrbitGenerator n B ∧ A=LinearMap.toContinuousLinearMap B}

noncomputable def inverseOperatorGroup (n:ℕ):Submonoid (InverseCLM n):=(inverseOperatorMonoid n).topologicalClosure

theorem inverseOperatorMonoid_generator (A:EndOp (PlaneFock n)) (hA:InverseOrbitGenerator n A):
    LinearMap.toContinuousLinearMap A∈inverseOperatorMonoid n:=
  Submonoid.subset_closure ⟨A,hA,rfl⟩

theorem inverseOperatorMonoid_norm (A:InverseCLM n) (hA:A∈inverseOperatorMonoid n):
    ∀ x:PlaneFock n,‖A x‖=‖x‖:=by
  induction hA using Submonoid.closure_induction with
  | mem B hB=>
    obtain ⟨C,hC,rfl⟩:=hB
    exact inverseOrbitGenerator_norm C hC
  | one=>intro x; rfl
  | mul B C hB hC ihB ihC=>
    intro x
    rw [ContinuousLinearMap.mul_apply,ihB,ihC]

theorem inverseOperatorGroup_norm (A:InverseCLM n) (hA:A∈inverseOperatorGroup n) (x:PlaneFock n):
    ‖A x‖=‖x‖:=by
  have hclosed:IsClosed {A:InverseCLM n|‖A x‖=‖x‖}:=
    isClosed_eq (ContinuousLinearMap.apply ℂ (PlaneFock n) x).continuous.norm continuous_const
  have hsub:(inverseOperatorMonoid n:Set (InverseCLM n))⊆{A:InverseCLM n|‖A x‖=‖x‖}:=
    fun A hA=>inverseOperatorMonoid_norm A hA x
  exact closure_minimal hsub hclosed (by
    change A ∈ ((inverseOperatorMonoid n).topologicalClosure:Set (InverseCLM n)) at hA
    rwa [Submonoid.coe_topologicalClosure] at hA)

theorem inverseOperatorGroup_compact (n:ℕ):IsCompact (inverseOperatorGroup n:Set (InverseCLM n)):=by
  apply (isCompact_closedBall (0:InverseCLM n) 1).of_isClosed_subset (Submonoid.isClosed_topologicalClosure _)
  intro A hA
  rw [Metric.mem_closedBall,dist_zero_right]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [inverseOperatorGroup_norm A hA x,one_mul]

theorem inverseOperatorMonoid_star (A:InverseCLM n) (hA:A∈inverseOperatorMonoid n):
    star A∈inverseOperatorMonoid n:=by
  induction hA using Submonoid.closure_induction with
  | mem B hB=>
    obtain ⟨C,hC,rfl⟩:=hB
    rw [ContinuousLinearMap.star_eq_adjoint,←LinearMap.adjoint_toContinuousLinearMap,←LinearMap.star_eq_adjoint]
    exact inverseOperatorMonoid_generator _ (inverseGenerator_star C hC)
  | one=>rw [star_one]; exact Submonoid.one_mem _
  | mul B C hB hC ihB ihC=>rw [star_mul]; exact Submonoid.mul_mem _ ihC ihB

theorem inverseOperatorGroup_star (A:InverseCLM n) (hA:A∈inverseOperatorGroup n):
    star A∈inverseOperatorGroup n:=by
  have hcont:Continuous (fun A:InverseCLM n=>star A):=ContinuousLinearMap.adjoint.continuous
  have himg:(fun A:InverseCLM n=>star A) '' (inverseOperatorMonoid n:Set (InverseCLM n))⊆(inverseOperatorMonoid n:Set (InverseCLM n)):=by
    rintro _ ⟨B,hB,rfl⟩
    exact inverseOperatorMonoid_star B hB
  have hmem:A∈closure (inverseOperatorMonoid n:Set (InverseCLM n)):=by
    change A ∈ ((inverseOperatorMonoid n).topologicalClosure:Set (InverseCLM n)) at hA
    rwa [Submonoid.coe_topologicalClosure] at hA
  exact closure_mono himg (image_closure_subset_closure_image hcont ⟨A,hmem,rfl⟩)

theorem inverseOperatorGroup_unitary (A:InverseCLM n) (hA:A∈inverseOperatorGroup n):
    star A*A=1 ∧ A*star A=1:=by
  have h:= (ContinuousLinearMap.norm_map_iff_adjoint_comp_self A).mp (inverseOperatorGroup_norm A hA)
  have H:= (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (star A)).mp (inverseOperatorGroup_norm _ (inverseOperatorGroup_star A hA))
  change star A*A=1 at h
  change star (star A)*star A=1 at H
  exact ⟨h,by rwa [star_star] at H⟩

end YangEvenCuts
