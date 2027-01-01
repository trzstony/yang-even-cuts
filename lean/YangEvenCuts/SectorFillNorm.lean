import YangEvenCuts.SectorThreeSupport
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n:ℕ}

def sectorPure (j:ℕ) (u:PlaneFock n):Prop:=
  ∀ M,u M≠0→M.card=2*j∧∀ k∈M,subsetMate k∉M

theorem sector_powerset_bernoulli {ι:Type*} [DecidableEq ι] (S:Finset ι) (a:ℝ):
    ∑ K∈S.powerset,a^K.card*(1-a)^(S.card-K.card)=1:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp
  | insert i S hi ih=>
    rw [Finset.powerset_insert]
    have hdis:Disjoint S.powerset (S.powerset.image (insert i)):=by
      apply Finset.disjoint_left.mpr
      intro K hK hK'
      obtain ⟨J,hJ,rfl⟩:=Finset.mem_image.mp hK'
      exact hi ((Finset.mem_powerset.mp hK) (Finset.mem_insert_self _ _))
    rw [Finset.sum_union hdis,Finset.sum_image]
    · rw [Finset.card_insert_of_notMem hi]
      have h0:(∑ K∈S.powerset,a^K.card*(1-a)^(S.card+1-K.card))=(1-a)*∑ K∈S.powerset,a^K.card*(1-a)^(S.card-K.card):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro K hK
        have H:=Finset.card_le_card (Finset.mem_powerset.mp hK)
        rw [show S.card+1-K.card=S.card-K.card+1 by omega,pow_succ]
        ring
      have h1:(∑ K∈S.powerset,a^(insert i K).card*(1-a)^(S.card+1-(insert i K).card))=a*∑ K∈S.powerset,a^K.card*(1-a)^(S.card-K.card):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro K hK
        have hni:i∉K:=fun H=>hi ((Finset.mem_powerset.mp hK) H)
        rw [Finset.card_insert_of_notMem hni,show S.card+1-(K.card+1)=S.card-K.card by omega,pow_succ]
        ring
      rw [h0,h1,ih]
      ring
    · intro I hI J hJ H
      have hiI:i∉I:=fun HH=>hi ((Finset.mem_powerset.mp hI) HH)
      have hiJ:i∉J:=fun HH=>hi ((Finset.mem_powerset.mp hJ) HH)
      have HH:=congrArg (fun K:Finset ι=>K.erase i) H
      simpa [hiI,hiJ] using HH

noncomputable def sectorFillWeight (a:ℝ) (F E:ℕ):ℝ:=
  (Real.sqrt a)^F*(Real.sqrt (1-a))^E

noncomputable def sectorFill (a:ℝ) (u:PlaneFock n):PlaneFock n:=
  WithLp.toLp 2 (fun S=>(sectorFillWeight a (sectorFullPlanes S).card ((sectorFreePlanes (subsetSingles S)).card-(sectorFullPlanes S).card):ℂ)*u (subsetSingles S))

theorem sectorFill_apply (a:ℝ) (u:PlaneFock n) (S:Finset (Fin (2*n))):
    sectorFill a u S=(sectorFillWeight a (sectorFullPlanes S).card ((sectorFreePlanes (subsetSingles S)).card-(sectorFullPlanes S).card):ℂ)*u (subsetSingles S):=rfl

theorem sectorFillWeight_sq (a:ℝ) (ha:0≤a) (ha1:a≤1) (F E:ℕ):
    sectorFillWeight a F E^2=a^F*(1-a)^E:=by
  unfold sectorFillWeight
  rw [mul_pow,←pow_mul,←pow_mul,show F*2=2*F by omega,show E*2=2*E by omega,pow_mul,pow_mul,Real.sq_sqrt ha,Real.sq_sqrt (by linarith)]

theorem sectorFill_block (a:ℝ) (u:PlaneFock n) (M:Finset (Fin (2*n))) (K:Finset (Fin n))
    (hM:∀ k∈M,subsetMate k∉M) (hK:K⊆sectorFreePlanes M):
    sectorFill a u (M∪pairCoords K)=(sectorFillWeight a K.card ((sectorFreePlanes M).card-K.card):ℂ)*u M:=by
  rw [sectorFill_apply,sectorBlock_full M K hM hK,sectorBlock_singles M K hM hK]

theorem sectorFill_mask_norm (a:ℝ) (ha:0≤a) (ha1:a≤1) (u:PlaneFock n) (M:Finset (Fin (2*n)))
    (hM:∀ k∈M,subsetMate k∉M):
    ‖subsetSector M (sectorFill a u)‖^2=‖u M‖^2:=by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  let A:=((sectorFreePlanes M).powerset).image (fun K=>M∪pairCoords K)
  have he:(∑ S:Finset (Fin (2*n)),‖subsetSector M (sectorFill a u) S‖^2)=
      ∑ S∈A,‖subsetSector M (sectorFill a u) S‖^2:=by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S hS hnot
    rw [subsetSector_apply]
    have H:subsetSingles S≠M:=by
      intro h
      apply hnot
      have hfree:sectorFullPlanes S⊆sectorFreePlanes M:=by rw [←h]; exact sectorFull_free S
      exact Finset.mem_image.mpr ⟨sectorFullPlanes S,Finset.mem_powerset.mpr hfree,by rw [←h,sectorFull_singles_union]⟩
    simp [H]
  rw [he]
  unfold A
  rw [Finset.sum_image]
  · calc
      _ = ∑ K∈(sectorFreePlanes M).powerset,
        (a^K.card*(1-a)^((sectorFreePlanes M).card-K.card))*‖u M‖^2:=by
          apply Finset.sum_congr rfl
          intro K hK
          have hsub:=Finset.mem_powerset.mp hK
          rw [subsetSector_apply,if_pos (sectorBlock_singles M K hM hsub),sectorFill_block a u M K hM hsub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sectorFillWeight_sq a ha ha1]
      _ = _:=by rw [←Finset.sum_mul,sector_powerset_bernoulli,one_mul]
  · intro I hI J hJ H
    exact (sectorBlock_full M I hM (Finset.mem_powerset.mp hI)).symm.trans ((congrArg sectorFullPlanes H).trans (sectorBlock_full M J hM (Finset.mem_powerset.mp hJ)))

theorem sectorFill_mask_invalid (a:ℝ) (u:PlaneFock n) (M:Finset (Fin (2*n))) (hM:¬∀ k∈M,subsetMate k∉M):
    subsetSector M (sectorFill a u)=0:=by
  ext S
  rw [subsetSector_apply]
  have H:subsetSingles S≠M:=by
    intro h
    apply hM
    rw [←h]
    exact sectorSingle_valid S
  simp [H]

theorem sectorFill_norm (a:ℝ) (ha:0≤a) (ha1:a≤1) (u:PlaneFock n)
    (hu:∀ M,u M≠0→∀ k∈M,subsetMate k∉M):
    ‖sectorFill a u‖^2=‖u‖^2:=by
  rw [sectorNorm_partition (sectorFill a u),EuclideanSpace.norm_sq_eq u]
  apply Finset.sum_congr rfl
  intro M hM
  by_cases h:∀ k∈M,subsetMate k∉M
  · exact sectorFill_mask_norm a ha ha1 u M h
  · rw [sectorFill_mask_invalid a u M h,norm_zero,zero_pow (by decide)]
    have H:u M=0:=by by_contra HH; exact h (hu M HH)
    simp [H]

theorem sectorFill_even (a:ℝ) (u:PlaneFock n) (j:ℕ) (hu:sectorPure j u):IsEvenFock (sectorFill a u):=by
  intro S hS
  by_contra H
  have HH:u (subsetSingles S)≠0:=by intro hh; rw [sectorFill_apply,hh,mul_zero] at H; exact H rfl
  have hc:= (hu _ HH).1
  have hcard:=sectorFull_card S
  apply hS
  exact ⟨j+(sectorFullPlanes S).card,by omega⟩

end YangEvenCuts
