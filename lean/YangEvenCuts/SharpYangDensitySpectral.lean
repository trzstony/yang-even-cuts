import YangEvenCuts.SharpYangPermutation
import Mathlib.Analysis.Matrix.PosDef
namespace YangEvenCuts
open scoped BigOperators ComplexOrder Matrix InnerProductSpace
set_option maxHeartbeats 900000

theorem densityQuad_dot {ι:Type*} [Fintype ι] (A:Matrix ι ι ℂ) (x:ι→ℂ):
    densityQuad A x=(star x ⬝ᵥ A.mulVec x).re:=by
  unfold densityQuad dotProduct Matrix.mulVec
  simp only [dotProduct,Pi.star_apply,Finset.mul_sum,mul_assoc]

theorem densityQuad_scaled {ι:Type*} [Fintype ι] (A:Matrix ι ι ℂ) (a:ℝ) (x:ι→ℂ):
    densityQuad A ((a:ℂ) • x)=a^2*densityQuad A x:=by
  rw [densityQuad_dot,densityQuad_dot,Matrix.mulVec_smul,star_smul,smul_dotProduct,dotProduct_smul]
  simp only [Complex.star_def,Complex.conj_ofReal,smul_eq_mul]
  rw [←mul_assoc,←pow_two,←Complex.ofReal_pow]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem normSq_pos_of_ne {d k:ℕ} (x:Form d k) (hx:x≠0):0<normSq x:=by
  by_contra! H
  exact hx (funext ((normSq_eq_zero_iff x).mp (le_antisymm H (normSq_nonneg _))))

theorem densityQuad_bound_all {d k:ℕ} (A:Matrix (DetIndex d k) (DetIndex d k) ℂ) (B:ℝ)
    (H:∀ x:Form d k,IsUnit x→densityQuad A x≤B) (x:Form d k):
    densityQuad A x≤B*normSq x:=by
  by_cases hx:x=0
  · subst x
    simp [densityQuad,normSq]
  have hp:=normSq_pos_of_ne x hx
  let y:=normForm x
  have hy:IsUnit y:=normForm_unit x hp
  have H1:=H y hy
  have he:x=(Real.sqrt (normSq x):ℂ) • y:=by
    ext I
    unfold y normForm
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [←mul_assoc]
    have H0:(Real.sqrt (normSq x):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hp).ne'
    rw [Complex.ofReal_inv,mul_inv_cancel₀ H0,one_mul]
  conv_lhs=>rw [he,densityQuad_scaled,Real.sq_sqrt hp.le]
  exact (mul_le_mul_of_nonneg_left H1 hp.le).trans_eq (by ring)

theorem density_dot_one {ι:Type*} [Fintype ι] [DecidableEq ι] (x:ι→ℂ):
    star x ⬝ᵥ ((1:Matrix ι ι ℂ).mulVec x)=((∑ i,‖x i‖^2 : ℝ):ℂ):=by
  rw [Matrix.one_mulVec]
  unfold dotProduct
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.star_apply,Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]

theorem densityQuad_slack_psd {d k:ℕ} (A:Matrix (DetIndex d k) (DetIndex d k) ℂ)
    (hA:A.IsHermitian) (B:ℝ) (H:∀ x:Form d k,IsUnit x→densityQuad A x≤B):
    (((B:ℂ) • (1:Matrix (DetIndex d k) (DetIndex d k) ℂ))-A).PosSemidef:=by
  classical
  let M:=((B:ℂ) • (1:Matrix (DetIndex d k) (DetIndex d k) ℂ))-A
  have hM:M.IsHermitian:=(Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint (B:ℂ))).sub hA
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨hM,?_⟩
  intro x
  have H1:=densityQuad_bound_all A B H x
  have HH:star x ⬝ᵥ M.mulVec x=(B:ℂ)*(normSq x:ℂ)-star x ⬝ᵥ A.mulVec x:=by
    unfold M
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,density_dot_one]
    rfl
  rw [RCLike.nonneg_iff]
  constructor
  · change 0≤(star x ⬝ᵥ M.mulVec x).re
    rw [HH,Complex.sub_re,←Complex.ofReal_mul,Complex.ofReal_re,←densityQuad_dot]
    linarith
  · have Hstar:=hM.star_dotProduct_mulVec_comm x x
    change star (star x ⬝ᵥ M.mulVec x)=star x ⬝ᵥ M.mulVec x at Hstar
    change (star x ⬝ᵥ M.mulVec x).im=0
    have HIm:=congrArg Complex.im Hstar
    rw [Complex.star_def,Complex.conj_im] at HIm
    linarith

theorem densityQuad_saturating_eigenvector {d k:ℕ} (A:Matrix (DetIndex d k) (DetIndex d k) ℂ)
    (hA:A.IsHermitian) (B:ℝ) (H:∀ x:Form d k,IsUnit x→densityQuad A x≤B)
    (x:Form d k) (hx:IsUnit x) (he:densityQuad A x=B):
    A.mulVec x=(B:ℂ) • x:=by
  classical
  let M:=((B:ℂ) • (1:Matrix (DetIndex d k) (DetIndex d k) ℂ))-A
  have hM:M.PosSemidef:=densityQuad_slack_psd A hA B H
  have H0:star x ⬝ᵥ M.mulVec x=0:=by
    apply Complex.ext
    · change (star x ⬝ᵥ M.mulVec x).re=0
      unfold M
      rw [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,density_dot_one]
      change ((B:ℂ)*(normSq x:ℂ)-star x ⬝ᵥ A.mulVec x).re=0
      rw [show normSq x=1 from hx,Complex.ofReal_one,mul_one,Complex.sub_re,Complex.ofReal_re,←densityQuad_dot,he,sub_self]
    · exact (RCLike.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg x)).2
  have Hv:=hM.dotProduct_mulVec_zero_iff.mp H0
  unfold M at Hv
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at Hv
  exact Hv.symm

theorem hermitian_eigenvalue_index {ι:Type*} [Fintype ι] [DecidableEq ι]
    (A:Matrix ι ι ℂ) (hA:A.IsHermitian) (B:ℝ) (x:ι→ℂ) (hx:x≠0)
    (he:A.mulVec x=(B:ℂ) • x):
    ∃ j:ι,hA.eigenvalues j=B:=by
  have H:Module.End.HasEigenvector A.toLin' (B:ℂ) x:=⟨Module.End.mem_eigenspace_iff.mpr he,hx⟩
  have Hs:(B:ℂ)∈spectrum ℂ A:=by
    rw [←Matrix.spectrum_toLin']
    exact (Module.End.hasEigenvalue_of_hasEigenvector H).mem_spectrum
  rw [hA.spectrum_eq_image_range] at Hs
  obtain ⟨_,⟨j,rfl⟩,hj⟩:=Hs
  exact ⟨j,Complex.ofReal_injective hj⟩

theorem physical_eigenvalues_bound_of_wedge {d k l:ℕ} {B:ℝ} (hl:l≤d) (hB0:0≤B)
    (hB:∀ x:Form d k,∀ y:Form d l,IsUnit x→IsUnit y→normSq (wedge x y)≤B)
    (ρ:Matrix (DetIndex d (k+l)) (DetIndex d (k+l)) ℂ) (hp:ρ.PosSemidef) (ht:ρ.trace=1) (j:TensorIndex d k):
    ((physicalCut_positive_trace (k:=k) (l:=l) ρ hp ht).1.isHermitian.eigenvalues j)≤B:=by
  classical
  let A:Matrix (TensorIndex d k) (TensorIndex d k) ℂ:=physicalCut ρ
  let hA:A.IsHermitian:=(physicalCut_positive_trace ρ hp ht).1.isHermitian
  let lam:=hA.eigenvalues j
  by_cases h0:lam=0
  · change lam≤B; rw [h0]; exact hB0
  have hx:((hA.eigenvectorBasis j:EuclideanSpace ℂ (TensorIndex d k)):TensorVec d k)≠0:=by
    intro H
    have HH:‖hA.eigenvectorBasis j‖=1:=hA.eigenvectorBasis.orthonormal.norm_eq_one j
    have hz:(hA.eigenvectorBasis j:EuclideanSpace ℂ (TensorIndex d k))=0:=by ext i; exact congrFun H i
    rw [hz,norm_zero] at HH; norm_num at HH
  have he:A.mulVec (hA.eigenvectorBasis j)=lam • (hA.eigenvectorBasis j:TensorVec d k):=hA.mulVec_eigenvectorBasis j
  have hcomplex:(lam:ℂ)≠0:=by exact_mod_cast h0
  obtain ⟨x,hx0,hxE⟩:=(physicalCut_nonzero_eigenvalue_iff ρ hp ht (lam:ℂ) hcomplex).mp
    ⟨_,hx,by
      ext T
      have H := congrFun he T
      simpa only [Pi.smul_apply,Complex.real_smul,smul_eq_mul] using H⟩
  obtain ⟨i,hi⟩:=hermitian_eigenvalue_index (mixedCutRDM ρ) (mixedCut_positive_trace ρ hp ht).1.isHermitian lam x hx0 hxE
  change lam≤B
  rw [←hi]
  exact mixedCut_eigenvalues_le hl hB ρ hp ht i

end YangEvenCuts
