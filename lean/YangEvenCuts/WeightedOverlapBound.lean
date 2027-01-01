import YangEvenCuts.WeightedOverlapScalars
import YangEvenCuts.ExchangeNormReturn

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def weightedLeftVec (u v:Fin d→ℝ) (x:Reused.Fk (Fin d)) : CopyFock (Fin d) :=
  IsNilpotent.exp (copyContraction (fun i=>(u i+v i)⁻¹))
    (tensorVec (fockD (fun i=>Real.sqrt (u i+v i)*weightedA (u i) (v i)) x)
      (fockD (fun i=>Real.sqrt (u i+v i)*weightedA (u i) (v i)) x))

noncomputable def weightedRightVec (u v:Fin d→ℝ) (y:Reused.Fk (Fin d)) : CopyFock (Fin d) :=
  IsNilpotent.exp (copyContraction (fun i=> -(u i+v i)))
    (tensorVec (fockD (fun i=>(Real.sqrt (u i+v i))⁻¹*weightedB (u i) (v i)) y)
      (fockD (fun i=>(Real.sqrt (u i+v i))⁻¹*weightedB (u i) (v i)) y))

theorem weightedLeftVec_adjoint (u v:Fin d→ℝ) (x:Reused.Fk (Fin d))
    (hu:∀ i,0<u i) (hv:∀ i,0<v i) :
    star (IsNilpotent.exp (copyContraction (fun i=> -u i))) (weightedLeftVec u v x)=
      (∏ i:Fin d,(dilationG (u i):ℂ)) • copyRot u Finset.univ
        (exchangeContractionVec (fun i=>dilationXi (u i) (v i)) x) := by
  unfold weightedLeftVec exchangeContractionVec
  rw [star_copyContraction_exp,← mul_apply_eq_comp,globalDilationExp u v hu hv]
  simp only [mul_apply_eq_comp,LinearMap.smul_apply,tensorOp_tensorVec,LinearMap.map_smul]
  simp only [← mul_apply_eq_comp,fockD_mul]
  have he : (fun i:Fin d=>(dilationG (u i))⁻¹*(Real.sqrt (u i+v i)*weightedA (u i) (v i)))=
      exchangeRootB (fun i=>dilationXi (u i) (v i)) := by
    funext i
    exact weightedA_rootB (u i) (v i) (hu i) (hv i)
  rw [he]

theorem weightedRightVec_factor (u v:Fin d→ℝ) (y:Reused.Fk (Fin d))
    (hu:∀ i,0<u i) (hv:∀ i,0<v i) :
    weightedRightVec u v y=
      IsNilpotent.exp (copyContraction (fun i=> -u i)) (exchangeContractionVec (fun i=> -v i) y) := by
  unfold weightedRightVec exchangeContractionVec
  have he : (fun i:Fin d=> -(u i+v i))=(fun i=> -u i+ -v i) := by funext i; ring
  have hb : (fun i:Fin d=>(Real.sqrt (u i+v i))⁻¹*weightedB (u i) (v i))=
      exchangeRootB (fun i=> -v i) := by
    funext i
    exact weightedB_rootB (u i) (v i) (hu i) (hv i)
  rw [he,copyContraction_exp_add,mul_apply_eq_comp,hb]

theorem weightedOverlap_bound (u v:Fin d→ℝ) (x y:Reused.Fk (Fin d)) (p q:ℕ)
    (hu:∀ i,0<u i) (hv:∀ i,0<v i)
    (hxr:∀ S,star (x S)=x S) (hyr:∀ S,star (y S)=y S)
    (hx:∀ S,S.card≠p→x S=0) (hy:∀ S,S.card≠q→y S=0) :
    ‖⟪weightedLeftVec u v x,weightedRightVec u v y⟫_ℂ‖≤
      (∏ i:Fin d,dilationG (u i))*‖x‖^2*‖y‖^2 := by
  rw [weightedRightVec_factor u v y hu hv,← LinearMap.adjoint_inner_left,← LinearMap.star_eq_adjoint,
    weightedLeftVec_adjoint u v x hu hv]
  have h:=norm_inner_le_norm (𝕜:=ℂ)
    ((∏ i:Fin d,(dilationG (u i):ℂ)) • copyRot u Finset.univ (exchangeContractionVec (fun i=>dilationXi (u i) (v i)) x))
    (exchangeContractionVec (fun i=> -v i) y)
  apply h.trans
  rw [norm_smul,copyRot_norm,norm_prod]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (dilationG_pos _)]
  have h₁ : ‖exchangeContractionVec (fun i=>dilationXi (u i) (v i)) x‖≤‖x‖^2 :=
    le_of_sq_le_sq (by simpa only [← pow_mul] using exchangeContractionVec_rotate _ x p hxr hx) (sq_nonneg _)
  have h₂ : ‖exchangeContractionVec (fun i=> -v i) y‖≤‖y‖^2 :=
    le_of_sq_le_sq (by simpa only [← pow_mul] using exchangeContractionVec_rotate _ y q hyr hy) (sq_nonneg _)
  have hg : 0≤∏ i:Fin d,dilationG (u i) := Finset.prod_nonneg (fun i _=>(dilationG_pos (u i)).le)
  gcongr <;> positivity

end
end YangEvenCuts
