import YangEvenCuts.StringDeflateEndpoint
import YangEvenCuts.EnvelopeTopPairing
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n:ℕ}

noncomputable def rigidityDual (z:PlaneFock n):PlaneFock n:=
  WithLp.toLp 2 (fun I=>star (shuffleSign I (Finset.univ\I)*z (Finset.univ\I)))

theorem rigidityDual_apply (z:PlaneFock n) (I:Finset (Fin (2*n))):
    rigidityDual z I=star (shuffleSign I (Finset.univ\I)*z (Finset.univ\I)):=rfl

theorem rigidityDual_coord_norm (z:PlaneFock n) (I:Finset (Fin (2*n))):
    ‖rigidityDual z I‖=‖z (Finset.univ\I)‖:=by rw [rigidityDual_apply,norm_star,norm_mul,shuffleSign_norm_one,one_mul]

theorem rigidityDual_norm (z:PlaneFock n):‖rigidityDual z‖=‖z‖:=by
  have H:‖rigidityDual z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    let e:Finset (Fin (2*n))≃Finset (Fin (2*n)):=
      {toFun:=fun I=>Finset.univ\I,invFun:=fun I=>Finset.univ\I,
       left_inv:=by intro I; ext j; simp,right_inv:=by intro I; ext j; simp}
    apply Fintype.sum_equiv e _ _
    intro I
    rw [rigidityDual_coord_norm]
    rfl
  nlinarith [norm_nonneg z,norm_nonneg (rigidityDual z)]

theorem rigidityDual_volume (x y z:PlaneFock n):
    Inner.inner ℂ (rigidityDual z) (wedgeFock x y)=fullVolume x y z:=by
  change _=wedgeFock (wedgeFock x y) z Finset.univ
  rw [PiLp.inner_apply,wedgeFock_top_coeff]
  apply Finset.sum_congr rfl
  intro I hi
  simp only [RCLike.inner_apply,rigidityDual_apply]
  change wedgeFock x y I*star (star (shuffleSign I (Finset.univ\I)*z (Finset.univ\I)))=_
  rw [star_star]
  ring

theorem rigidityDual_grade (z:PlaneFock n) (r t:ℕ) (hn:r+t=n) (hz:sectorGradeSupport t z):
    sectorGradeSupport r (rigidityDual z):=by
  intro I hI
  have H:‖rigidityDual z I‖≠0:=norm_ne_zero_iff.mpr hI
  rw [rigidityDual_coord_norm] at H
  have Hc:=hz _ (norm_ne_zero_iff.mp H)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at Hc
  have Hn:I.card≤2*n:=by simpa using Finset.card_le_univ I
  omega

theorem rigiditySingles_complement (S:Finset (Fin (2*n))):
    subsetSingles (Finset.univ\S)=(subsetSingles S).image subsetMate:=by
  classical
  ext i
  simp only [subsetSingles,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not,Finset.mem_image]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨subsetMate i,⟨h2,by rw [subsetMate_involutive]; exact h1⟩,subsetMate_involutive i⟩
  · rintro ⟨j,⟨h1,h2⟩,rfl⟩
    exact ⟨h2,by rw [subsetMate_involutive]; exact h1⟩

theorem rigiditySingles_complement_card (S:Finset (Fin (2*n))):
    (subsetSingles (Finset.univ\S)).card=(subsetSingles S).card:=by
  rw [rigiditySingles_complement]
  exact Finset.card_image_of_injective _ (fun i j h=>by simpa only [subsetMate_involutive] using congrArg subsetMate h)

theorem rigidityDual_singles (z:PlaneFock n) (j:ℕ) (hz:sectorSinglesDegree j z):
    sectorSinglesDegree j (rigidityDual z):=by
  intro I hI
  have H:‖rigidityDual z I‖≠0:=norm_ne_zero_iff.mpr hI
  rw [rigidityDual_coord_norm] at H
  have Hc:=hz _ (norm_ne_zero_iff.mp H)
  rwa [rigiditySingles_complement_card] at Hc

theorem rigidityPair_complement (I:Finset (Fin n)):
    Finset.univ\pairCoords I=pairCoords (Finset.univ\I):=by
  ext k
  obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
  simp [coord_mem]

theorem rigidityDual_pair_coeff (z:PlaneFock n) (I:Finset (Fin n)):
    ‖rigidityDual z (pairCoords I)‖=‖z (pairCoords (Finset.univ\I))‖:=by rw [rigidityDual_coord_norm,rigidityPair_complement]

theorem rigidityDual_paired (z:PlaneFock n) (r t:ℕ) (hn:r+t=n) (hz:sectorPairedSupport t z):
    sectorPairedSupport r (rigidityDual z):=by
  intro I hI
  have H:‖rigidityDual z I‖≠0:=norm_ne_zero_iff.mpr hI
  rw [rigidityDual_coord_norm] at H
  obtain ⟨J,hJ,hc⟩:=hz _ (norm_ne_zero_iff.mp H)
  refine ⟨Finset.univ\J,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hJ]; omega
  · rw [←rigidityPair_complement,←hc]
    ext j
    simp

end YangEvenCuts
