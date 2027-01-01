import YangEvenCuts.SectorPhaseCommon
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

def sectorPairedSupport (r:ℕ) (x:PlaneFock n):Prop:=
  ∀ U,x U≠0→∃ I:Finset (Fin n),I.card=r∧U=pairCoords I

def sectorGradeSupport (r:ℕ) (x:PlaneFock n):Prop:=
  ∀ U,x U≠0→U.card=2*r

theorem sectorPairedSupport_grade (r:ℕ) (x:PlaneFock n) (h:sectorPairedSupport r x):sectorGradeSupport r x:=by
  intro U hU
  obtain ⟨I,hI,rfl⟩:=h U hU
  rw [pairCoords_card,hI]

theorem sectorGradeSupport_even (r:ℕ) (x:PlaneFock n) (h:sectorGradeSupport r x):IsEvenFock x:=by
  intro U hU
  by_contra H
  have he:=h U H
  exact hU ⟨r,by omega⟩

theorem sector_pair_attainment (r s t:ℕ) (hn:n=r+s+t) (hr:0<r)
    (x y z:PlaneFock n) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (hpx:sectorPairedSupport r x) (hgy:sectorGradeSupport s y)
    (hvol:‖fullVolume x y z‖^2=yang r s t):
    ‖wedgeFock x y‖^2=yang r s t ∧ sectorPairedSupport s y:=by
  have hb:=sector_paired_arbitrary r s t hn x y hpx hgy
  rw [hx,hy,one_pow,mul_one,mul_one] at hb
  have h:=fullVolume_pair_bound x y z
  rw [hz,mul_one] at h
  have hp:‖fullVolume x y z‖^2≤‖wedgeFock x y‖^2:=by gcongr
  rw [hvol] at hp
  have heq:=le_antisymm hb hp
  refine ⟨heq,?_⟩
  apply sector_paired_equality_forces_paired r s t hn hr x y (by rw [hx]; norm_num) hpx hgy
  rw [hx,hy,one_pow,mul_one,mul_one]
  exact heq

theorem sector_fullVolume_swap23 (x y z:PlaneFock n) (hy:IsEvenFock y):
    fullVolume x y z=fullVolume x z y:=by
  change wedgeFock (wedgeFock x y) z Finset.univ=wedgeFock (wedgeFock x z) y Finset.univ
  rw [wedgeFock_assoc,wedgeFock_even_comm_all y z hy,←wedgeFock_assoc]

theorem sector_fullVolume_swap12 (x y z:PlaneFock n) (hx:IsEvenFock x):
    fullVolume x y z=fullVolume y x z:=by
  change wedgeFock (wedgeFock x y) z Finset.univ=wedgeFock (wedgeFock y x) z Finset.univ
  rw [wedgeFock_even_comm_all x y hx]

theorem sector_triple_paired (r s t:ℕ) (hn:n=r+s+t) (hr:0<r) (hs:0<s)
    (x y z:PlaneFock n) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (hpx:sectorPairedSupport r x) (hgy:sectorGradeSupport s y) (hgz:sectorGradeSupport t z)
    (hvol:‖fullVolume x y z‖^2=yang r s t):
    sectorPairedSupport s y ∧ sectorPairedSupport t z ∧
      ‖wedgeFock x y‖^2=yang r s t ∧ ‖wedgeFock x z‖^2=yang r t s ∧
      ‖wedgeFock y z‖^2=yang s t r:=by
  obtain ⟨hxy,hpy⟩:=sector_pair_attainment r s t hn hr x y z hx hy hz hpx hgy hvol
  have hvol':‖fullVolume x z y‖^2=yang r t s:=by
    rw [←sector_fullVolume_swap23 x y z (sectorGradeSupport_even s y hgy),←yang_swap₂₃]
    exact hvol
  obtain ⟨hxz,hpz⟩:=sector_pair_attainment r t s (by omega) hr x z y hx hz hy hpx hgz hvol'
  have hvol'':‖fullVolume y z x‖^2=yang s t r:=by
    rw [←sector_fullVolume_swap23 y x z (sectorGradeSupport_even r x (sectorPairedSupport_grade r x hpx)),
      ←sector_fullVolume_swap12 x y z (sectorGradeSupport_even r x (sectorPairedSupport_grade r x hpx)),
      ←yang_swap₂₃ s r t,←yang_swap₁₂ r s t]
    exact hvol
  obtain ⟨hyz,_⟩:=sector_pair_attainment s t r (by omega) hs y z x hy hz hx hpy hgz hvol''
  exact ⟨hpy,hpz,hxy,hxz,hyz⟩

theorem sectorPairedSupport_norm (r:ℕ) (x:PlaneFock n) (hx:sectorPairedSupport r x):
    ‖x‖^2=sectorNormSq Finset.univ r (fun I=>x (pairCoords I)):=by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  unfold sectorNormSq
  let A:Finset (Finset (Fin (2*n))):=((Finset.univ:Finset (Fin n)).powersetCard r).image pairCoords
  have H:(∑ S:Finset (Fin (2*n)),‖x S‖^2)=∑ S∈A,‖x S‖^2:=by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S hS hnot
    have hz:x S=0:=by
      by_contra hh
      obtain ⟨I,hI,rfl⟩:=hx S hh
      apply hnot
      exact Finset.mem_image.mpr ⟨I,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hI⟩,rfl⟩
    rw [hz,norm_zero,zero_pow (by decide)]
  rw [H]
  unfold A
  rw [Finset.sum_image (fun I _ J _ h=>pairCoords_injective n h)]

theorem sectorPairedSupport_mul (r s:ℕ) (x y:PlaneFock n) (hx:sectorPairedSupport r x) (hy:sectorPairedSupport s y):
    sectorPairedSupport (r+s) (wedgeFock x y):=by
  intro S hS
  rw [sector_wedgeFock_powerset] at hS
  have H:∃ U∈S.powerset,shuffleSign U (S\U)*x U*y (S\U)≠0:=by
    by_contra! H
    rw [Finset.sum_eq_zero H] at hS
    exact hS rfl
  obtain ⟨U,hU,hne⟩:=H
  obtain ⟨I,hi,hI⟩:=hx U (fun h=>hne (by simp [h]))
  obtain ⟨J,hj,hJ⟩:=hy (S\U) (fun h=>hne (by simp [h]))
  have hu:U∪(S\U)=S:=Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hU)
  have hd:Disjoint U (S\U):=Finset.disjoint_sdiff
  have hd':Disjoint (pairCoords I) (pairCoords J):=by rw [←hI,←hJ]; exact hd
  have hU':pairCoords (I∪J)=S:=by rw [pairCoords_union,←hI,←hJ]; exact hu
  exact ⟨I∪J,by rw [Finset.card_union_of_disjoint ((pairCoords_disjoint I J).mp hd'),hi,hj],hU'.symm⟩

theorem sectorPairedSupport_mul_norm (r s:ℕ) (x y:PlaneFock n) (hx:sectorPairedSupport r x) (hy:sectorPairedSupport s y):
    ‖wedgeFock x y‖^2=sectorNormSq Finset.univ (r+s) (sectorMul r (fun I=>x (pairCoords I)) (fun I=>y (pairCoords I))):=by
  rw [sectorPairedSupport_norm (r+s) _ (sectorPairedSupport_mul r s x y hx hy)]
  apply sectorNormSq_eq
  intro K hK
  have hM:∀ k∈(∅:Finset (Fin (2*n))),subsetMate k∉(∅:Finset (Fin (2*n))):=by simp
  have H:=sectorBlock_mul_coeff r x y ∅ K hx hM (by simp [sectorFreePlanes,sectorUsedPlanes])
  simpa only [Finset.empty_union] using H

end YangEvenCuts
