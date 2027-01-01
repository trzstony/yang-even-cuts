import YangEvenCuts.RigidityTangent
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

noncomputable def rigidityFlatAvoid (n c:ℕ):ℝ:=((n:ℝ)-c)*((n:ℝ)-c-1)/((n:ℝ)*((n:ℝ)-1))

noncomputable def rigidityPairCost (c a b:ℕ):ℝ:=((a:ℝ)+1)*((b:ℝ)+1)/(((c:ℝ)+a+1)*((c:ℝ)+b+1))

theorem rigidityFlat_cost_product (n c a b:ℕ) (hn:n=c+a+b+2):
    yang c a b*rigidityFlatAvoid n c=yang c (a+1) (b+1)*rigidityPairCost c a b:=by
  have H:=rigidityQuadratic_flat_cost c a b
  unfold rigidityFlatAvoid rigidityPairCost
  have hnR:(n:ℝ)=c+a+b+2:=by exact_mod_cast hn
  rw [hnR,show (c:ℝ)+a+b+2-c=(a:ℝ)+b+2 by ring,
    show (a:ℝ)+b+2-1=(a:ℝ)+b+1 by ring,
    show (c:ℝ)+a+b+2-1=(c:ℝ)+a+b+1 by ring]
  have HY:yang c (a+1) (b+1)≠0:=(yang_pos _ _ _).ne'
  field_simp [HY] at H ⊢
  nlinarith only [H]

theorem rigidityQuadratic_volume_sq (n c a b:ℕ) (hn:n=c+a+b+2)
    (R x z:PlaneFock n) (hR:sectorPairedSupport c R) (hx:sectorGradeSupport (a+1) x)
    (hoff:∀ I:Finset (Fin n),x (pairCoords I)=0)
    (L:ℝ) (hL0:0≤L)
    (hL:∀ i h:Fin n,i≠h→sectorNormSq ((Finset.univ.erase i).erase h) c (fun I=>R (pairCoords I))≤L):
    ‖fullVolume R x z‖^2≤yang c a b*L*(‖x‖^2*‖z‖^2):=by
  have W:=rigidityQuadratic_wedge_sum c (a+1) (b+1) (by omega) R x hR hx hoff L hL0 hL
  simp only [Nat.add_sub_cancel] at W
  have H:=pow_le_pow_left₀ (norm_nonneg _) (fullVolume_pair_bound R x z) 2
  rw [mul_pow] at H
  exact H.trans ((mul_le_mul_of_nonneg_right W (sq_nonneg _)).trans_eq (by ring))

theorem rigidityQuadratic_volume_Q (n c a b:ℕ) (hn:n=c+a+b+2)
    (t:Fin n→ℝ) (ht:∀ i,0≤t i) (hc:0<subsetElem Finset.univ t c)
    (x z:PlaneFock n) (hx:sectorGradeSupport (a+1) x)
    (hoff:∀ I:Finset (Fin n),x (pairCoords I)=0)
    (ε:ℝ) (hε:0≤ε)
    (hL:∀ i h:Fin n,i≠h→
      sectorNormSq ((Finset.univ.erase i).erase h) c (fun I=>subsetQ t c (pairCoords I))≤rigidityFlatAvoid n c*(1+ε)):
    ‖fullVolume (subsetQ t c) x z‖^2≤yang c (a+1) (b+1)*rigidityPairCost c a b*(1+ε)*(‖x‖^2*‖z‖^2):=by
  have hflat:0≤rigidityFlatAvoid n c:=by
    unfold rigidityFlatAvoid
    have H:((c+2:ℕ):ℝ)≤n:=by exact_mod_cast (show c+2≤n by omega)
    push_cast at H
    positivity [show 0≤(n:ℝ)-c by linarith,show 0≤(n:ℝ)-c-1 by linarith,show 0≤(n:ℝ)-1 by linarith [Nat.cast_nonneg (α:=ℝ) c]]
  have H:=rigidityQuadratic_volume_sq n c a b hn (subsetQ t c) x z (stringLocalQ_paired_support _ c) hx hoff _ (by positivity) hL
  refine H.trans_eq ?_
  rw [show yang c a b*(rigidityFlatAvoid n c*(1+ε))=(yang c a b*rigidityFlatAvoid n c)*(1+ε) by ring,rigidityFlat_cost_product n c a b hn]

theorem rigidityQuadratic_volume_dual (n m c a b:ℕ) (hn:n=c+a+b+2) (hm:m+c=n)
    (t:Fin n→ℝ) (ht:∀ i,0≤t i) (he:0<subsetElem Finset.univ t m)
    (x z:PlaneFock n) (hx:sectorGradeSupport (a+1) x)
    (hoff:∀ I:Finset (Fin n),x (pairCoords I)=0)
    (ε:ℝ) (hε:0≤ε)
    (hinc:∀ j:Fin n,subsetInclusion Finset.univ t m {j}≤(m:ℝ)/n+ε):
    ‖fullVolume (rigidityDual (subsetQ t m)) x z‖^2≤
      yang c (a+1) (b+1)*(rigidityPairCost c a b + (1/((n:ℝ)-1)+2*ε+ε^2))*(‖x‖^2*‖z‖^2):=by
  let L:=rigidityFlatAvoid n c+1/((n:ℝ)-1)+2*ε+ε^2
  have h2:2≤n:=by omega
  have hnR:((m:ℝ)+(c:ℝ))=n:=by exact_mod_cast hm
  have hL0:0≤L:=by
    unfold L rigidityFlatAvoid
    have H:((c+2:ℕ):ℝ)≤n:=by exact_mod_cast (show c+2≤n by omega)
    push_cast at H
    positivity [show 0≤(n:ℝ)-c by linarith,show 0≤(n:ℝ)-c-1 by linarith,show 0≤(n:ℝ)-1 by linarith [Nat.cast_nonneg (α:=ℝ) c]]
  have Href:∀ i h:Fin n,i≠h→sectorNormSq ((Finset.univ.erase i).erase h) c (fun I=>rigidityDual (subsetQ t m) (pairCoords I))≤L:=by
    intro i h hne
    refine (rigidityReference_dual_avoid t ht m c hm he i h hne ε hε hinc).trans ?_
    have H:=rigidity_flat_inclusion_additive n m h2 (by omega) ε hε
    unfold L rigidityFlatAvoid
    rw [show (n:ℝ)-c=m by linarith]
    exact H
  have H:=rigidityQuadratic_volume_sq n c a b hn (rigidityDual (subsetQ t m)) x z
    (rigidityDual_paired _ c m (by omega) (stringLocalQ_paired_support _ m)) hx hoff L hL0 Href
  have HY:=sector_yang_decrement_mono c a b
  have HE:0≤1/((n:ℝ)-1)+2*ε+ε^2:=by
    have H:(2:ℝ)≤n:=by exact_mod_cast h2
    positivity [show 0≤(n:ℝ)-1 by linarith]
  refine H.trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold L
  rw [show yang c a b*(rigidityFlatAvoid n c+1/((n:ℝ)-1)+2*ε+ε^2)=
    yang c a b*rigidityFlatAvoid n c+yang c a b*(1/((n:ℝ)-1)+2*ε+ε^2) by ring,rigidityFlat_cost_product n c a b hn]
  have HH:=mul_le_mul_of_nonneg_right HY HE
  nlinarith only [HH]

end YangEvenCuts
