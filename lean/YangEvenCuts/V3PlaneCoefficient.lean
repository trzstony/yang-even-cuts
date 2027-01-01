import YangEvenCuts.PairPerpBound
import YangEvenCuts.TwoFormLowerBridge
import YangEvenCuts.GenericPairCAR
import YangEvenCuts.InverseGraphNormal
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n:ℕ}
local notation "P" => HilbertForm (2*n) 2
local notation "I" => Fin (Module.finrank ℂ P)
attribute [local irreducible] pairGram normalizedLower
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- Spectral diagonalization bounds a single nonnegative eigenvalue's contribution. -/
theorem v3_spectral_one_term {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A:EndOp E) (hA:A.IsSymmetric)
    (hpos:∀ i,0≤hA.eigenvalues rfl i) (i₀:Fin (Module.finrank ℂ E)) (v:E):
    hA.eigenvalues rfl i₀*‖Inner.inner ℂ (hA.eigenvectorBasis rfl i₀) v‖^2≤
      (Inner.inner ℂ v (A v)).re := by
  have h:=symmetric_power_quadratic A hA v 1
  simp only [pow_one] at h
  rw [h,←(hA.eigenvectorBasis rfl).repr_apply_apply]
  let F : Fin (Module.finrank ℂ E) → ℝ := fun i=>hA.eigenvalues rfl i*‖(hA.eigenvectorBasis rfl).repr v i‖^2
  change F i₀≤∑ i,F i
  exact Finset.single_le_sum (f:=F) (s:=Finset.univ) (fun i _=>mul_nonneg (hpos i) (sq_nonneg _)) (Finset.mem_univ i₀)

theorem v3Leading_eigenvalue (R:ℝ) (ξ:PlaneFock n) (i₀:I):
    ‖normalizedLower R (leadingPairForm R ξ i₀) ξ‖^2=
       (pairGram_symmetric R ξ).eigenvalues rfl i₀ := by
  let hA:=pairGram_symmetric R ξ
  let b:=hA.eigenvectorBasis rfl
  have hb:‖b i₀‖=1:=b.orthonormal.norm_eq_one i₀
  have he:pairGram R ξ (b i₀)=(hA.eigenvalues rfl i₀:ℂ) • b i₀:=hA.apply_eigenvectorBasis rfl i₀
  have hpos:=pairGram_eigen_nonneg R ξ (b i₀) _ hb he
  change ‖normalizedLower R (conjugatePair (b i₀)) ξ‖^2=_
  rw [pairGram_eigen_norm R ξ (b i₀) _ hb he,Real.sq_sqrt hpos]

theorem v3_conjugate_inner_norm (w:P) (f:Form (2*n) 2):
    ‖Inner.inner ℂ w (conjugatePairVector (WithLp.toLp 2 f:P))‖=
      ‖inner (conjugatePair w) f‖:=by
  have h:=conjugatePairVector_inner (conjugatePairVector w) (WithLp.toLp 2 f:P)
  rw [conjugatePairVector_involutive] at h
  rw [h,norm_star]
  congr 1
  rw [PiLp.inner_apply]
  change (∑ i:DetIndex (2*n) 2,f i*star (conjugatePair w i))=_
  simp only [inner,mul_comm]

/-- The leading normalized Gram eigenvalue gives a lower bound on the
occupation of every test form, weighted by its overlap with the eigenform. -/
theorem v3Leading_overlap (R:ℝ) (hR:0<R) (ξ:PlaneFock n) (i₀:I)
    (f:Form (2*n) 2):
    R*‖normalizedLower R (leadingPairForm R ξ i₀) ξ‖^2*
      ‖inner (leadingPairForm R ξ i₀) f‖^2≤‖twoFormLower f ξ‖^2:=by
  let hA:=pairGram_symmetric R ξ
  let b:=hA.eigenvectorBasis rfl
  let v:P:=conjugatePairVector (WithLp.toLp 2 f)
  have hv:conjugatePair v=f:=by funext i; exact star_star (f i)
  have he (i:I):pairGram R ξ (b i)=(hA.eigenvalues rfl i:ℂ) • b i:=hA.apply_eigenvectorBasis rfl i
  have hz (i:I):0≤hA.eigenvalues rfl i:=pairGram_eigen_nonneg R ξ (b i) _ (b.orthonormal.norm_eq_one i) (he i)
  have h:=v3_spectral_one_term (pairGram R ξ) hA hz i₀ v
  have hm:=v3_conjugate_inner_norm (b i₀) f
  change ‖Inner.inner ℂ (b i₀) v‖=‖inner (leadingPairForm R ξ i₀) f‖ at hm
  rw [hm,pairGram_quad,hv,normalizedLower_norm R hR,div_pow,Real.sq_sqrt hR.le] at h
  have h' := (le_div_iff₀ hR).mp h
  rw [v3Leading_eigenvalue]
  calc
    _=(hA.eigenvalues rfl i₀*‖inner (leadingPairForm R ξ i₀) f‖^2)*R:=by
      change R*hA.eigenvalues rfl i₀*‖inner (leadingPairForm R ξ i₀) f‖^2=_
      exact mul_rotate R _ _
    _≤_:=h'

theorem v3Leading_plane_coefficient (R:ℝ) (hR:0<R) (ξ:PlaneFock n) (hξ:‖ξ‖=1) (i₀:I)
    (e:Frame (2*n)) (j:Fin n):
    R*‖normalizedLower R (leadingPairForm R ξ i₀) ξ‖^2*
      ‖inner (leadingPairForm R ξ i₀) (wedge (e.vec (evenCoord j)) (e.vec (oddCoord j)))‖^2≤1:=by
  apply (v3Leading_overlap R hR ξ i₀ _).trans
  rw [twoFormLower_wedge,mul_apply_eq_comp]
  have hh:‖frameAnn e (oddCoord j) (frameAnn e (evenCoord j) ξ)‖≤1:=
    (car_ann_contraction (frameAnn e) (frameAnn_CAR e) _ _).trans
      ((car_ann_contraction (frameAnn e) (frameAnn_CAR e) _ _).trans_eq hξ)
  simpa using pow_le_pow_left₀ (norm_nonneg _) hh 2

theorem v3Leading_plane_small (s:ℕ) (hs:0<s) (R:ℝ) (hR:0<R) (ξ:PlaneFock n) (hξ:‖ξ‖=1) (i₀:I)
    (e:Frame (2*n)) (j:Fin n) (hμ:(s:ℝ)/4≤R*‖normalizedLower R (leadingPairForm R ξ i₀) ξ‖^2):
    ‖inner (leadingPairForm R ξ i₀) (wedge (e.vec (evenCoord j)) (e.vec (oddCoord j)))‖^2≤4/(s:ℝ):=by
  have hh:=v3Leading_plane_coefficient R hR ξ hξ i₀ e j
  apply (le_div_iff₀ (by exact_mod_cast hs : (0:ℝ)<s)).mpr
  nlinarith only [hh,mul_le_mul_of_nonneg_right hμ (sq_nonneg ‖inner (leadingPairForm R ξ i₀) (wedge (e.vec (evenCoord j)) (e.vec (oddCoord j)))‖)]

/-- A real plane coefficient is exactly the overlap in an orthonormal frame. -/
theorem v3_plane_coefficient_inner (e:Frame (2*n)) (b:Fin n→ℝ) (j:Fin n):
    inner (frameExteriorForm e (inversePairForm b)) (wedge (e.vec (evenCoord j)) (e.vec (oddCoord j)))=(b j:ℂ) := by
  have hpair:frameExteriorForm e (detBasis (pairIndex (singletonIndex j)))=
      wedge (e.vec (evenCoord j)) (e.vec (oddCoord j)):=by
    have hstandard:wedge ((standardFrame (2*n)).vec (evenCoord j)) ((standardFrame (2*n)).vec (oddCoord j))=
        detBasis (pairIndex (singletonIndex j)):=by
      funext K
      rw [standard_pair_coeff,detBasis]
      split_ifs <;> simp_all
    rw [←hstandard,frameExteriorForm_wedge,inverseFrameForm_single,inverseFrameForm_single]
  rw [←hpair,←gradeEmbed_inner,frameExteriorForm_embed,frameExteriorForm_embed,frameExteriorMap_inner,gradeEmbed_inner]
  unfold inner detBasis
  rw [Finset.sum_eq_single (pairIndex (singletonIndex j))]
  · rw [ite_eq_left rfl,mul_one,inversePairForm_coeff,Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have H:pairIndex (singletonIndex i)≠pairIndex (singletonIndex j):=
        fun H=>hij (singletonIndex_injective n (pairIndex_injective n 1 H))
      simp [H]
    · simp
  · intro T _ hI; simp [hI]
  · simp

theorem v3Leading_frame_coefficients (s:ℕ) (hs:0<s) (R:ℝ) (hR:0<R)
    (ξ:PlaneFock n) (hξ:‖ξ‖=1) (i₀:I)
    (hμ:(s:ℝ)/4≤R*‖normalizedLower R (leadingPairForm R ξ i₀) ξ‖^2):
    ∃ e:Frame (2*n),∃ b:Fin n→ℝ,(∀ j,0≤b j) ∧ (∑ j,b j^2)=1 ∧
      (∀ K,leadingPairForm R ξ i₀ K=∑ j,(b j:ℂ)*wedge (e.vec (evenCoord j)) (e.vec (oddCoord j)) K) ∧
      ∀ j,b j^2≤4/(s:ℝ) := by
  obtain ⟨e,b,hb,hsum,hw⟩:=twoForm_unit_frame n (leadingPairForm R ξ i₀) (leadingPairForm_unit R ξ i₀)
  refine ⟨e,b,hb,hsum,hw,?_⟩
  intro j
  have hh:=v3Leading_plane_small s hs R hR ξ hξ i₀ e j hμ
  have he:leadingPairForm R ξ i₀=frameExteriorForm e (inversePairForm b):=by
    rw [inverseFramePairForm]
    funext K
    rw [hw K,Finset.sum_apply]
    rfl
  rw [he,v3_plane_coefficient_inner,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb j)] at hh
  exact hh

end
end YangEvenCuts
