import YangEvenCuts.HessianOperator

/-! Exact block-diagonal construction on the same real Hilbert
direct sum as the Hessian. -/
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {U V W:Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

noncomputable def blockDiag3 (A:U→ₗ[ℝ] U) (B:V→ₗ[ℝ] V) (C:W→ₗ[ℝ] W) :
    RealThreeSum U V W→ₗ[ℝ] RealThreeSum U V W where
  toFun p := realThreeVec (A p.fst) (B p.snd.fst) (C p.snd.snd)
  map_add' p q := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp only [realThreeVec,WithLp.ofLp_toLp,WithLp.ofLp_add,Prod.fst_add,
        WithLp.add_fst,map_add]
    · apply WithLp.ofLp_injective
      apply Prod.ext <;> simp only [realThreeVec,WithLp.ofLp_toLp,WithLp.ofLp_add,Prod.fst_add,
        Prod.snd_add,WithLp.add_fst,WithLp.add_snd,map_add]
  map_smul' a p := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp only [realThreeVec,WithLp.ofLp_toLp,WithLp.ofLp_smul,Prod.smul_fst,
        WithLp.smul_fst,map_smul,RingHom.id_apply]
    · apply WithLp.ofLp_injective
      apply Prod.ext <;> simp only [realThreeVec,WithLp.ofLp_toLp,WithLp.ofLp_smul,
        Prod.smul_fst,Prod.smul_snd,WithLp.smul_fst,WithLp.smul_snd,map_smul,RingHom.id_apply]

theorem blockDiag3_symmetric (A:U→ₗ[ℝ] U) (B:V→ₗ[ℝ] V) (C:W→ₗ[ℝ] W)
    (hA:A.IsSymmetric) (hB:B.IsSymmetric) (hC:C.IsSymmetric) :
    (blockDiag3 A B C).IsSymmetric := by
  intro p q
  change ⟪A p.fst,q.fst⟫_ℝ+(⟪B p.snd.fst,q.snd.fst⟫_ℝ+⟪C p.snd.snd,q.snd.snd⟫_ℝ)=
    ⟪p.fst,A q.fst⟫_ℝ+(⟪p.snd.fst,B q.snd.fst⟫_ℝ+⟪p.snd.snd,C q.snd.snd⟫_ℝ)
  rw [hA,hB,hC]

theorem blockDiag3_norm_sq (A:U→ₗ[ℝ] U) (B:V→ₗ[ℝ] V) (C:W→ₗ[ℝ] W) (p:RealThreeSum U V W) :
    ‖blockDiag3 A B C p‖^2=‖A p.fst‖^2+‖B p.snd.fst‖^2+‖C p.snd.snd‖^2 := by
  rw [threeSum_sq_norm]
  rfl

theorem blockDiag3_eigen_components (A:U→ₗ[ℝ] U) (B:V→ₗ[ℝ] V) (C:W→ₗ[ℝ] W)
    (p:RealThreeSum U V W) (a:ℝ) (h:blockDiag3 A B C p=a • p) :
    A p.fst=a • p.fst ∧ B p.snd.fst=a • p.snd.fst ∧ C p.snd.snd=a • p.snd.snd := by
  exact ⟨congrArg (fun q:RealThreeSum U V W => q.fst) h,
    congrArg (fun q:RealThreeSum U V W => q.snd.fst) h,
    congrArg (fun q:RealThreeSum U V W => q.snd.snd) h⟩

theorem blockDiag3_eigen_from_components (A:U→ₗ[ℝ] U) (B:V→ₗ[ℝ] V) (C:W→ₗ[ℝ] W)
    (p:RealThreeSum U V W) (a:ℝ) (ha:A p.fst=a • p.fst) (hb:B p.snd.fst=a • p.snd.fst)
    (hc:C p.snd.snd=a • p.snd.snd) : blockDiag3 A B C p=a • p := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · exact ha
  · apply WithLp.ofLp_injective
    apply Prod.ext
    · exact hb
    · exact hc

end
end YangEvenCuts
