import YangEvenCuts.SectorTriplePhaseActual
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

noncomputable def sectorPhaseMonomial (z:Fin n→ℂ) (j:ℕ):PairedForm n j:=
  fun I=>∏ i∈I.val,z i

theorem sectorPhaseMonomial_mul (z:Fin n→ℂ) (i j:ℕ) (a b:ℂ):
    pairedMul (a • sectorPhaseMonomial z i) (b • sectorPhaseMonomial z j)=
      (((i+j).choose i:ℂ)*(a*b)) • sectorPhaseMonomial z (i+j):=by
  funext K
  have h:=pairedMul_const a b K
  unfold pairedMul at h ⊢
  change (∑ I:DetIndex n i,∑ J:DetIndex n j,if Disjoint I.val J.val ∧ I.val∪J.val=K.val then
      (a*sectorPhaseMonomial z i I)*(b*sectorPhaseMonomial z j J) else 0)=
      ((i+j).choose i:ℂ)*(a*b)*sectorPhaseMonomial z (i+j) K
  rw [←h,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro I hI
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro J hJ
  split_ifs with hh
  · unfold sectorPhaseMonomial
    rw [←hh.2,Finset.prod_union hh.1]
    ring
  · simp

theorem sectorPhasePair_eq_monomial (z:Fin n→ℂ):
    subsetComplexPairForm z=embedPaired (sectorPhaseMonomial z 1):=by
  funext I
  rw [subsetComplexPairForm_coeff]
  unfold embedPaired subsetPairIdx
  have hsing:Function.Bijective (singletonIndex (d:=n)):=⟨singletonIndex_injective n,singletonIndex_surjective n⟩
  let e:=Equiv.ofBijective (singletonIndex (d:=n)) hsing
  apply Fintype.sum_equiv e _ _
  intro p
  change (if pairIndex (singletonIndex p)=I then z p else 0)=_
  simp [e,sectorPhaseMonomial,singletonIndex]
  split_ifs <;> simp_all

theorem sectorPhasePair_twoPower (z:Fin n→ℂ) (j:ℕ):
    twoPower (subsetComplexPairForm z) j=embedPaired ((j.factorial:ℂ) • sectorPhaseMonomial z j):=by
  induction j with
  | zero =>
    funext K
    let I:DetIndex n 0:=⟨∅,Finset.card_empty⟩
    have hK:pairIndex I=K:=by
      apply Subtype.ext
      have hK':K.val=∅:=Finset.card_eq_zero.mp K.property
      simp [I,pairIndex,pairCoords,hK']
    rw [←hK,embedPaired_at]
    simp [twoPower,sectorPhaseMonomial,I]
  | succ j ih =>
    change regrade (by omega :2*j+2=2*(j+1)) (wedge (twoPower (subsetComplexPairForm z) j) (subsetComplexPairForm z))=_
    rw [ih,sectorPhasePair_eq_monomial,show sectorPhaseMonomial z 1=(1:ℂ) • sectorPhaseMonomial z 1 by simp,wedge_embedded,
      sectorPhaseMonomial_mul]
    congr 1
    simp [Nat.choose_symm (by omega : j≤j+1),Nat.factorial_succ,Nat.cast_mul,mul_comm]

theorem sectorPhaseMonomial_norm (ζ:Fin n→ℂ) (hζ:∀ i,‖ζ i‖=1) (j:ℕ) (a:ℂ):
    normSq (a • sectorPhaseMonomial ζ j)= (n.choose j:ℝ)*‖a‖^2:=by
  unfold normSq
  have H:∀ I:DetIndex n j,‖(a • sectorPhaseMonomial ζ j) I‖^2=‖a‖^2:=by
    intro I
    unfold sectorPhaseMonomial
    rw [Pi.smul_apply,smul_eq_mul,norm_mul,norm_prod]
    simp [hζ]
  simp only [H,Finset.sum_const,Finset.card_univ,detIndex_card,nsmul_eq_mul]

noncomputable def sectorPhaseWeight (ζ:Fin n→ℂ) (k:Fin (2*n)):ℂ:=
    if ((subsetCoordEquiv n).symm k).1 then 1 else ζ ((subsetCoordEquiv n).symm k).2

theorem sectorPhaseWeight_coord (ζ:Fin n→ℂ) (b:Bool) (i:Fin n):
    sectorPhaseWeight ζ (coord b i)=if b then 1 else ζ i:=by
  unfold sectorPhaseWeight
  rw [show coord b i=(subsetCoordEquiv n) (b,i) from rfl,Equiv.symm_apply_apply]

noncomputable def sectorPhaseFrame (ζ:Fin n→ℂ) (hζ:∀ i,‖ζ i‖=1):Frame (2*n) where
  vec k:=sectorPhaseWeight ζ k • (standardFrame (2*n)).vec k
  orthonormal i j:=by
    have hNorm (k:Fin (2*n)):‖sectorPhaseWeight ζ k‖=1:=by
      obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
      rw [sectorPhaseWeight_coord]
      cases b <;> simp [hζ]
    have H:(inner (sectorPhaseWeight ζ i • (standardFrame (2*n)).vec i) (sectorPhaseWeight ζ j • (standardFrame (2*n)).vec j))=
      star (sectorPhaseWeight ζ i)*sectorPhaseWeight ζ j*inner ((standardFrame (2*n)).vec i) ((standardFrame (2*n)).vec j):=by
      unfold inner
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro K hK
      simp only [Pi.smul_apply,smul_eq_mul,star_mul]
      ring
    rw [H,(standardFrame (2*n)).orthonormal]
    by_cases hij:i=j
    · subst j
      rw [if_pos rfl,mul_one,Complex.star_def,Complex.conj_mul',hNorm]
      norm_num
    · rw [if_neg hij,mul_zero]

theorem sectorPhaseFrame_flat (ζ:Fin n→ℂ) (hζ:∀ i,‖ζ i‖=1):
    flatTwoForm (sectorPhaseFrame ζ hζ)=subsetComplexPairForm ζ:=by
  funext K
  unfold flatTwoForm subsetComplexPairForm
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change wedge (sectorPhaseWeight ζ (coord false i) • (standardFrame (2*n)).vec (evenCoord i))
    (sectorPhaseWeight ζ (coord true i) • (standardFrame (2*n)).vec (oddCoord i)) K=_
  rw [sectorPhaseWeight_coord,sectorPhaseWeight_coord]
  simp only [Bool.false_eq_true,if_false,if_true,one_smul,wedge_smul_left]

theorem sectorPhaseFrame_power (ζ:Fin n→ℂ) (hζ:∀ i,‖ζ i‖=1) (r:ℕ):
    twoPower (flatTwoForm (sectorPhaseFrame ζ hζ)) r=
      embedPaired ((r.factorial:ℂ) • sectorPhaseMonomial ζ r):=by
  rw [sectorPhaseFrame_flat,sectorPhasePair_twoPower]

theorem sectorPhaseFrame_normSq (ζ:Fin n→ℂ) (hζ:∀ i,‖ζ i‖=1) (r:ℕ):
    normSq (twoPower (flatTwoForm (sectorPhaseFrame ζ hζ)) r)=(n.choose r:ℝ)*(r.factorial:ℝ)^2:=by
  rw [sectorPhaseFrame_power,embedPaired_normSq,sectorPhaseMonomial_norm ζ hζ]
  norm_cast

theorem sectorPhaseFrame_Q (ζ:Fin n→ℂ) (hζ:∀ i,‖ζ i‖=1) (r:ℕ) (hr:r≤n):
    Q (flatTwoForm (sectorPhaseFrame ζ hζ)) r=
      embedPaired (((Real.sqrt (n.choose r:ℝ):ℂ)⁻¹) • sectorPhaseMonomial ζ r):=by
  have hfac:0<(r.factorial:ℝ):=by positivity
  have hn:0<(n.choose r:ℝ):=by exact_mod_cast Nat.choose_pos hr
  unfold Q normForm
  rw [sectorPhaseFrame_normSq ζ hζ,Real.sqrt_mul hn.le,Real.sqrt_sq hfac.le,sectorPhaseFrame_power]
  funext K
  by_cases h:∃ I:DetIndex n r,pairIndex I=K
  · obtain ⟨I,rfl⟩:=h
    rw [embedPaired_at,embedPaired_at]
    simp only [Pi.smul_apply,smul_eq_mul]
    push_cast
    have hf:(r.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero r
    have hs:(Real.sqrt (n.choose r:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr hn).ne'
    field_simp
  · have H:∀ I:DetIndex n r,pairIndex I≠K:=fun I H=>h ⟨I,H⟩
    rw [embedPaired_zero _ _ H,embedPaired_zero _ _ H,mul_zero]

end YangEvenCuts
