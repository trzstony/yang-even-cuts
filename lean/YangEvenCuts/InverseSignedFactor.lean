import YangEvenCuts.InverseOverlapNorm
import YangEvenCuts.WeightedWedgeHomogeneous
import YangEvenCuts.InverseH
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem inverse_conjFock_apply {ι:Type*} [Fintype ι] [LinearOrder ι] (x:Reused.Fk ι) (I:Finset ι):
    conjFock x I=star (x I):=rfl

theorem inverse_conjFock_involutive {ι:Type*} [Fintype ι] [LinearOrder ι] (x:Reused.Fk ι):
    conjFock (conjFock x)=x:=by ext I; simp only [inverse_conjFock_apply,star_star]

theorem inverse_conjFock_weight {ι:Type*} [Fintype ι] [LinearOrder ι] (b:ι→ℝ) (x:Reused.Fk ι):
    conjFock (fockD b x)=fockD b (conjFock x):=by
  ext I
  simp only [inverse_conjFock_apply,fockD_apply,star_mul,fockWeight_real]
  ring

theorem inverse_weight_parity (b:Fin d→ℝ) (x:Reused.Fk (Fin d)) (e:ℕ) (hx:InverseFixedParity e x):
    InverseFixedParity e (fockD b x):=by
  intro S hS
  rw [fockD_apply,hx S hS,mul_zero]

noncomputable def inverseWeightedLeftVec (u v:Fin d→ℝ) (x:Reused.Fk (Fin d)) : CopyFock (Fin d) :=
  IsNilpotent.exp (copyContraction (fun i=>(u i+v i)⁻¹))
    (tensorVec (fockD (fun i=>Real.sqrt (u i+v i)*weightedA (u i) (v i)) (conjFock x))
      (fockD (fun i=>Real.sqrt (u i+v i)*weightedA (u i) (v i)) x))

noncomputable def inverseWeightedRightVec (u v:Fin d→ℝ) (y:Reused.Fk (Fin d)) : CopyFock (Fin d) :=
  IsNilpotent.exp (copyContraction (fun i=> -(u i+v i)))
    (tensorVec (fockD (fun i=>(Real.sqrt (u i+v i))⁻¹*weightedB (u i) (v i)) (conjFock y))
      (fockD (fun i=>(Real.sqrt (u i+v i))⁻¹*weightedB (u i) (v i)) y))

theorem inverseWeightedLeftVec_eq_overlap (u v:Fin d→ℝ) (x:Reused.Fk (Fin d)):
    inverseWeightedLeftVec u v x=inverseOverlapLeft (fun i=>u i+v i) (fockD (fun i=>weightedA (u i) (v i)) x):=by
  unfold inverseWeightedLeftVec inverseOverlapLeft
  rw [inverse_conjFock_weight]
  simp only [←mul_apply_eq_comp,fockD_mul]

theorem inverseWeightedRightVec_eq_overlap (u v:Fin d→ℝ) (y:Reused.Fk (Fin d)):
    inverseWeightedRightVec u v y=inverseOverlapRight (fun i=>u i+v i) (fockD (fun i=>weightedB (u i) (v i)) y):=by
  unfold inverseWeightedRightVec inverseOverlapRight
  rw [inverse_conjFock_weight]
  simp only [←mul_apply_eq_comp,fockD_mul]

theorem inverse_signed_overlap (u v:Fin d→ℝ) (x y:Reused.Fk (Fin d)) (hu:∀ i,0<u i) (hv:∀ i,0<v i)
    (hx:InverseFixedParity 0 x) (hy:InverseFixedParity 0 y):
    ⟪inverseWeightedLeftVec u v x,inverseWeightedRightVec u v y⟫_ℂ=
      ((‖wedgeFock (fockD (fun i=>weightedA (u i) (v i)) x)
        (fockD (fun i=>weightedB (u i) (v i)) y)‖^2:ℝ):ℂ):=by
  rw [inverseWeightedLeftVec_eq_overlap,inverseWeightedRightVec_eq_overlap]
  exact inverse_wedge_overlap_norm_eq _ (fun i=>add_pos (hu i) (hv i)) _ _
    (inverse_weight_parity _ _ _ hx) (inverse_weight_parity _ _ _ hy)

theorem inverse_weightedLeft_adjoint (u v:Fin d→ℝ) (x:Reused.Fk (Fin d))
    (hu:∀ i,0<u i) (hv:∀ i,0<v i) :
    star (IsNilpotent.exp (copyContraction (fun i=> -u i))) (inverseWeightedLeftVec u v x)=
      (∏ i:Fin d,(dilationG (u i):ℂ)) • copyRot u Finset.univ
        (complexContractionVec (fun i=>dilationXi (u i) (v i)) (conjFock x)) := by
  unfold inverseWeightedLeftVec complexContractionVec
  rw [inverse_conjFock_involutive,star_copyContraction_exp,←mul_apply_eq_comp,globalDilationExp u v hu hv]
  simp only [mul_apply_eq_comp,LinearMap.smul_apply,tensorOp_tensorVec,LinearMap.map_smul]
  simp only [←mul_apply_eq_comp,fockD_mul]
  have he : (fun i:Fin d=>(dilationG (u i))⁻¹*(Real.sqrt (u i+v i)*weightedA (u i) (v i)))=
      exchangeRootB (fun i=>dilationXi (u i) (v i)) := by
    funext i
    exact weightedA_rootB (u i) (v i) (hu i) (hv i)
  rw [he]

theorem inverse_weightedRight_factor (u v:Fin d→ℝ) (y:Reused.Fk (Fin d))
    (hu:∀ i,0<u i) (hv:∀ i,0<v i) :
    inverseWeightedRightVec u v y=
      IsNilpotent.exp (copyContraction (fun i=> -u i)) (complexContractionVec (fun i=> -v i) (conjFock y)) := by
  unfold inverseWeightedRightVec complexContractionVec
  rw [inverse_conjFock_involutive]
  have he : (fun i:Fin d=> -(u i+v i))=(fun i=> -u i+ -v i) := by funext i; ring
  have hb : (fun i:Fin d=>(Real.sqrt (u i+v i))⁻¹*weightedB (u i) (v i))=
      exchangeRootB (fun i=> -v i) := by
    funext i
    exact weightedB_rootB (u i) (v i) (hu i) (hv i)
  rw [he,copyContraction_exp_add,mul_apply_eq_comp,hb]

theorem inverse_signed_factorization (u v:Fin d→ℝ) (x y:Reused.Fk (Fin d)) (hu:∀ i,0<u i) (hv:∀ i,0<v i)
    (hx:InverseFixedParity 0 x) (hy:InverseFixedParity 0 y):
    ((‖wedgeFock (fockD (fun i=>weightedA (u i) (v i)) x)
      (fockD (fun i=>weightedB (u i) (v i)) y)‖^2:ℝ):ℂ)=
      ⟪(∏ i:Fin d,(dilationG (u i):ℂ)) • copyRot u Finset.univ
        (complexContractionVec (fun i=>dilationXi (u i) (v i)) (conjFock x)),
      complexContractionVec (fun i=> -v i) (conjFock y)⟫_ℂ:=by
  rw [←inverse_signed_overlap u v x y hu hv hx hy,inverse_weightedRight_factor _ _ _ hu hv,
    ←LinearMap.adjoint_inner_left,←LinearMap.star_eq_adjoint,inverse_weightedLeft_adjoint _ _ _ hu hv]
end YangEvenCuts
