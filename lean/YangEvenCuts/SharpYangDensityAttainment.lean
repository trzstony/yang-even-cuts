import YangEvenCuts.SharpYangDensitySpectral
namespace YangEvenCuts
open scoped BigOperators ComplexOrder Matrix InnerProductSpace
set_option maxHeartbeats 900000

theorem rigidity_regrade_unit {d k l:ℕ} (h:k=l) (x:Form d k) (hx:IsUnit x):
    IsUnit (regrade h x):=by subst l; exact hx

noncomputable def rigidityPairedState (a b c:ℕ) (e:Frame (2*(a+b+c))):Form (2*(a+b+c)) (2*a+2*b):=
    regrade (by omega:2*(a+b)=2*a+2*b) (Q (flatTwoForm e) (a+b))

theorem rigidityPairedState_unit (a b c:ℕ) (e:Frame (2*(a+b+c))):IsUnit (rigidityPairedState a b c e):=
  rigidity_regrade_unit _ _ (rigidityFlatUnit e (a+b) (by omega))

theorem rigidityPairedState_wedge (a b c:ℕ) (e:Frame (2*(a+b+c))):
    ∃ L:ℝ,0<L∧wedge (Q (flatTwoForm e) a) (Q (flatTwoForm e) b)=(L:ℂ) • rigidityPairedState a b c e:=by
  let v:=flatTwoForm e
  let A:=Real.sqrt (normSq (twoPower v a))
  let B:=Real.sqrt (normSq (twoPower v b))
  let C:=Real.sqrt (normSq (twoPower v (a+b)))
  have hA:0<A:=Real.sqrt_pos.2 (rigidityFlatPower_pos e a (by omega))
  have hB:0<B:=Real.sqrt_pos.2 (rigidityFlatPower_pos e b (by omega))
  have hC:0<C:=Real.sqrt_pos.2 (rigidityFlatPower_pos e (a+b) (by omega))
  have H:((A*B:ℝ):ℂ) • gradeEmbed (wedge (Q v a) (Q v b))=
      (C:ℂ) • gradeEmbed (rigidityPairedState a b c e):=by
    rw [Complex.ofReal_mul,←wedgeFock_grade,←smul_smul,←wedgeFock_smul_right,←wedgeFock_smul_left]
    rw [show (A:ℂ) • gradeEmbed (Q v a)=gradeEmbed (twoPower v a) from subset_normalizedPower_mul v a (rigidityFlatPower_pos e a (by omega)),
        show (B:ℂ) • gradeEmbed (Q v b)=gradeEmbed (twoPower v b) from subset_normalizedPower_mul v b (rigidityFlatPower_pos e b (by omega))]
    change wedgeFock (subsetPowerF v a) (subsetPowerF v b)=_
    rw [stringPower_add v b a,Nat.add_comm b a,rigidityPairedState,gradeEmbed_regrade]
    exact (subset_normalizedPower_mul v (a+b) (rigidityFlatPower_pos e (a+b) (by omega))).symm
  refine ⟨C/(A*B),by positivity,?_⟩
  apply gradeEmbed_injective
  rw [gradeEmbed_smul]
  have hAB:((A*B:ℝ):ℂ)≠0:=by exact_mod_cast (mul_pos hA hB).ne'
  have HE:=congrArg (fun x=>(((A*B:ℝ):ℂ)⁻¹) • x) H
  rw [smul_smul,inv_mul_cancel₀ hAB,one_smul,smul_smul] at HE
  rw [Complex.ofReal_div,div_eq_mul_inv,mul_comm (↑C:ℂ)]
  exact HE

theorem rigidityPairedState_overlap (a b c:ℕ) (e:Frame (2*(a+b+c)))
    (H:normSq (wedge (Q (flatTwoForm e) a) (Q (flatTwoForm e) b))=yang a b c):
    ‖inner (wedge (Q (flatTwoForm e) a) (Q (flatTwoForm e) b)) (rigidityPairedState a b c e)‖^2=yang a b c:=by
  let ψ:=rigidityPairedState a b c e
  let x:=Q (flatTwoForm e) a
  let y:=Q (flatTwoForm e) b
  obtain ⟨L,hL,hW⟩:=rigidityPairedState_wedge a b c e
  have hψ:IsUnit ψ:=rigidityPairedState_unit a b c e
  have hψnorm:‖gradeEmbed ψ‖=1:=by
    have HH:=gradeEmbed_norm ψ
    unfold IsUnit at hψ
    rw [hψ] at HH
    nlinarith [norm_nonneg (gradeEmbed ψ)]
  have hl:L^2=yang a b c:=by
    change normSq (wedge x y)=yang a b c at H
    rw [←gradeEmbed_norm,hW,gradeEmbed_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,hψnorm,mul_one] at H
    exact H
  rw [hW]
  have H1:inner ((L:ℂ) • ψ) ψ=(L:ℂ):=by
    rw [←gradeEmbed_inner,gradeEmbed_smul,inner_smul_left,inner_self_eq_norm_sq_to_K,hψnorm]
    simp only [Complex.ofReal_one,one_pow,mul_one,Complex.conj_ofReal]
    norm_num
  change ‖inner ((L:ℂ) • ψ) ψ‖^2=_
  rw [H1,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,hl]

theorem density_rankOne_unit {d k:ℕ} (ψ:Form d k) (hψ:IsUnit ψ):
    (Matrix.vecMulVec ψ (star ψ)).PosSemidef∧(Matrix.vecMulVec ψ (star ψ)).trace=1:=by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ,?_⟩
  rw [Matrix.trace_vecMulVec]
  unfold dotProduct
  have H:(∑ i,ψ i*(star ψ) i)=(normSq ψ:ℂ):=by
    unfold normSq
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [Pi.star_apply,Complex.star_def,Complex.mul_conj',Complex.ofReal_pow]
  rw [H,show normSq ψ=1 from hψ,Complex.ofReal_one]

theorem rigidityPairedState_physical_attains (a b c:ℕ) (e:Frame (2*(a+b+c)))
    (hB:∀ x:Form (2*(a+b+c)) (2*a),∀ y:Form (2*(a+b+c)) (2*b),IsUnit x→IsUnit y→normSq (wedge x y)≤yang a b c)
    (hW:normSq (wedge (Q (flatTwoForm e) a) (Q (flatTwoForm e) b))=yang a b c):
    let ψ:=rigidityPairedState a b c e
    let ρ:=Matrix.vecMulVec ψ (star ψ)
    ∃ j:TensorIndex (2*(a+b+c)) (2*a),
      ((physicalCut_positive_trace (k:=2*a) (l:=2*b) ρ (density_rankOne_unit ψ (rigidityPairedState_unit a b c e)).1
        (density_rankOne_unit ψ (rigidityPairedState_unit a b c e)).2).1.isHermitian.eigenvalues j)=yang a b c:=by
  classical
  dsimp only
  let ψ:=rigidityPairedState a b c e
  let ρ:=Matrix.vecMulVec ψ (star ψ)
  let x:=Q (flatTwoForm e) a
  let y:=Q (flatTwoForm e) b
  let A:Matrix (DetIndex (2*(a+b+c)) (2*a)) (DetIndex (2*(a+b+c)) (2*a)) ℂ:=mixedCutRDM ρ
  have hρ:=density_rankOne_unit ψ (rigidityPairedState_unit a b c e)
  have hA:= (mixedCut_positive_trace (k:=2*a) (l:=2*b) ρ hρ.1 hρ.2).1.isHermitian
  have hx:IsUnit x:=rigidityFlatUnit e a (by omega)
  have hy:IsUnit y:=rigidityFlatUnit e b (by omega)
  have Hb:∀ u:Form (2*(a+b+c)) (2*a),IsUnit u→densityQuad A u≤yang a b c:=
    mixedCut_bound_of_wedge (by omega) hB ρ hρ.1 hρ.2
  have hL:yang a b c≤densityQuad A x:=by
    unfold A ρ
    rw [mixedCutRDM_rankOne]
    have H:= (pureCutRDM_variational ψ x (by omega :2*b≤2*(a+b+c))).1 y hy
    change ‖inner (wedge x y) ψ‖^2≤densityQuad (pureCutMatrix ψ) x at H
    rwa [rigidityPairedState_overlap a b c e hW] at H
  have Heq:=le_antisymm (Hb x hx) hL
  have HE:=densityQuad_saturating_eigenvector A hA (yang a b c) Hb x hx Heq
  have hx0:x≠0:=by intro H; rw [H] at hx; simp [IsUnit,normSq] at hx
  obtain ⟨z,hz,hE⟩:=(physicalCut_nonzero_eigenvalue_iff (k:=2*a) (l:=2*b) ρ hρ.1 hρ.2 (yang a b c:ℂ) (by exact_mod_cast (yang_pos a b c).ne')).mpr ⟨x,hx0,HE⟩
  exact hermitian_eigenvalue_index (physicalCut ρ) (physicalCut_positive_trace ρ hρ.1 hρ.2).1.isHermitian (yang a b c) z hz hE

end YangEvenCuts
