import YangEvenCuts.RigidityDual
import YangEvenCuts.SectorPairedGeneral
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n:ℕ}

noncomputable def rigidityIndex (j:ℕ) (x:PlaneFock n):PlaneFock n:=
    WithLp.toLp 2 (fun S=>if (subsetSingles S).card=2*j then x S else 0)

theorem rigidityIndex_apply (j:ℕ) (x:PlaneFock n) (S:Finset (Fin (2*n))):
    rigidityIndex j x S=if (subsetSingles S).card=2*j then x S else 0:=rfl

theorem rigidityIndex_support (j:ℕ) (x:PlaneFock n) (S:Finset (Fin (2*n)))
    (h:rigidityIndex j x S≠0):(subsetSingles S).card=2*j∧x S≠0:=by
  rw [rigidityIndex_apply] at h
  split_ifs at h with H
  · exact ⟨H,h⟩
  · exact False.elim (h rfl)

theorem rigidityIndex_grade (p j:ℕ) (x:PlaneFock n) (hx:sectorGradeSupport p x):
    sectorGradeSupport p (rigidityIndex j x):=fun S h=>hx S (rigidityIndex_support j x S h).2

theorem rigidityIndex_singles (j:ℕ) (x:PlaneFock n):sectorSinglesDegree j (rigidityIndex j x):=
  fun S h=>(rigidityIndex_support j x S h).1

theorem rigidityIndex_zero (p j:ℕ) (x:PlaneFock n) (hx:sectorGradeSupport p x) (hj:p<j):
    rigidityIndex j x=0:=by
  ext S
  by_contra H
  have HS:=rigidityIndex_support j x S H
  have HH:=Finset.card_le_card (Finset.filter_subset (fun k=>subsetMate k∉S) S)
  change (subsetSingles S).card≤S.card at HH
  rw [HS.1,hx _ HS.2] at HH
  omega

theorem rigidityIndex_exists (p:ℕ) (x:PlaneFock n) (hx:sectorGradeSupport p x)
    (S:Finset (Fin (2*n))) (h:x S≠0):
    ∃ j≤p,(subsetSingles S).card=2*j:=by
  have H:=sectorFull_card S
  rw [hx S h] at H
  refine ⟨p-(sectorFullPlanes S).card,by omega,?_⟩
  omega

theorem rigidityIndex_sum (p:ℕ) (x:PlaneFock n) (hx:sectorGradeSupport p x):
    ∑ j∈Finset.range (p+1),rigidityIndex j x=x:=by
  classical
  ext S
  simp only [WithLp.ofLp_sum,Finset.sum_apply,rigidityIndex_apply]
  by_cases h:x S=0
  · simp [h]
  obtain ⟨j,hj,hj'⟩:=rigidityIndex_exists p x hx S h
  rw [Finset.sum_eq_single j]
  · rw [if_pos hj']
  · intro i hi hne
    rw [if_neg (by omega)]
  · intro H
    exact False.elim (H (Finset.mem_range.mpr (by omega)))

theorem rigidityIndex_norm_partition (p:ℕ) (x:PlaneFock n) (hx:sectorGradeSupport p x):
    ∑ j∈Finset.range (p+1),‖rigidityIndex j x‖^2=‖x‖^2:=by
  classical
  simp only [EuclideanSpace.norm_sq_eq,rigidityIndex_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases h:x S=0
  · simp [h]
  obtain ⟨j,hj,hj'⟩:=rigidityIndex_exists p x hx S h
  rw [Finset.sum_eq_single j]
  · rw [if_pos hj']
  · intro i hi hne
    rw [if_neg (by omega),norm_zero,zero_pow (by decide)]
  · intro H
    exact False.elim (H (Finset.mem_range.mpr (by omega)))

theorem rigidityIndex_inner_self (j:ℕ) (x y:PlaneFock n):
    Inner.inner ℂ (rigidityIndex j x) y=Inner.inner ℂ x (rigidityIndex j y):=by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro S hS
  rw [rigidityIndex_apply,rigidityIndex_apply]
  split_ifs <;> simp

theorem rigidityIndex_fixed (j:ℕ) (x:PlaneFock n) (hx:sectorSinglesDegree j x):
    rigidityIndex j x=x:=by
  ext S
  rw [rigidityIndex_apply]
  by_cases h:x S=0
  · simp [h]
  · rw [if_pos (hx S h)]

theorem rigidityIndex_orthogonal (i j:ℕ) (x y:PlaneFock n) (hne:i≠j)
    (hx:sectorSinglesDegree i x) (hy:sectorSinglesDegree j y):
    Inner.inner ℂ x y=0:=by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro S hS
  by_cases h:x S=0
  · simp [h]
  · have H:y S=0:=by by_contra H; exact hne (by have H1:=hx S h; have H2:=hy S H; omega)
    simp [H]

theorem rigidityIndex_mul (c j:ℕ) (R x:PlaneFock n) (hR:sectorPairedSupport c R) (hx:sectorSinglesDegree j x):
    sectorSinglesDegree j (wedgeFock R x):=by
  intro S hS
  rw [sector_wedgeFock_powerset] at hS
  have H:∃ U∈S.powerset,shuffleSign U (S\U)*R U*x (S\U)≠0:=by
    by_contra! H
    rw [Finset.sum_eq_zero H] at hS
    exact hS rfl
  obtain ⟨U,hU,hterm⟩:=H
  obtain ⟨I,hI,hpair⟩:=hR U (fun H=>hterm (by simp [H]))
  have HX:=hx (S\U) (fun H=>hterm (by simp [H]))
  have Hsub:=Finset.mem_powerset.mp hU
  have HH:U∪(S\U)=S:=Finset.union_sdiff_of_subset Hsub
  have HD:Disjoint U (S\U):=Finset.disjoint_sdiff
  rw [hpair] at HX
  rw [←HH,hpair,subsetSingles_union_paired I _ (hpair ▸ HD),HX]

end YangEvenCuts
