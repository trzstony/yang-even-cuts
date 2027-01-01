import YangEvenCuts.SubsetTangentEndpoint
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}
noncomputable local instance (S T:Finset (Fin (2*n))) : Decidable (subsetSingles S=T) := Classical.propDecidable _

theorem subsetSingles_union_paired (I:Finset (Fin n)) (J:Finset (Fin (2*n)))
    (h:Disjoint (pairCoords I) J):
    subsetSingles (pairCoords I∪J)=subsetSingles J:=by
  ext k
  simp only [subsetSingles,Finset.mem_filter,Finset.mem_union,not_or,subsetMate_mem_pair]
  have hdis:¬(k∈pairCoords I ∧ k∈J):=fun H => Finset.disjoint_left.mp h H.1 H.2
  have hmate:¬(k∈pairCoords I ∧ subsetMate k∈J):=fun H=>Finset.disjoint_left.mp h ((subsetMate_mem_pair I k).2 H.1) H.2
  tauto

noncomputable def subsetSector (M:Finset (Fin (2*n))) (x:PlaneFock n):PlaneFock n:=
  WithLp.toLp 2 (fun S=>if subsetSingles S=M then x S else 0)

theorem subsetSector_apply (M:Finset (Fin (2*n))) (x:PlaneFock n) (S:Finset (Fin (2*n))):
    subsetSector M x S=if subsetSingles S=M then x S else 0:=rfl

theorem subsetSector_inner (M:Finset (Fin (2*n))) (x y:PlaneFock n):
    Inner.inner ℂ (subsetSector M x) y=Inner.inner ℂ x (subsetSector M y):=by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro S hS
  rw [subsetSector_apply,subsetSector_apply]
  split_ifs <;> simp

theorem subsetWedge_sector (M:Finset (Fin (2*n))) (p q:PlaneFock n)
    (hp:∀ S,p S≠0→∃ I:Finset (Fin n),S=pairCoords I):
    subsetSector M (wedgeFock p q)=wedgeFock p (subsetSector M q):=by
  ext S
  rw [subsetSector_apply,wedgeFock_apply,wedgeFock_apply]
  split_ifs with hs
  · apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro J hJ
    by_cases hpi:p I=0
    · simp [hpi]
    obtain ⟨P,rfl⟩:=hp I hpi
    unfold wedgeKernel
    split_ifs with hd
    · rw [subsetSector_apply,if_pos (by rw [←hd.2,subsetSingles_union_paired _ _ hd.1] at hs; exact hs)]
    · simp
  · symm
    apply Finset.sum_eq_zero
    intro I hI
    apply Finset.sum_eq_zero
    intro J hJ
    by_cases hpi:p I=0
    · simp [hpi]
    obtain ⟨P,rfl⟩:=hp I hpi
    unfold wedgeKernel
    split_ifs with hd
    · rw [subsetSector_apply,if_neg (by intro H; apply hs; rw [←hd.2,subsetSingles_union_paired _ _ hd.1]; exact H),mul_zero]
    · simp

theorem subsetSector_gradeEmbed (M:Finset (Fin (2*n))) (u:Form (2*n) 2):
    subsetSector M (gradeEmbed u)=gradeEmbed (fun I=>if subsetSingles I.val=M then u I else 0):=by
  ext S
  rw [subsetSector_apply,gradeEmbed_at,gradeEmbed_at]
  by_cases H:S.card=2
  · simp only [dif_pos H]
  · simp [H]

theorem subsetPowerF_paired_support (t:Fin n→ℝ) (j:ℕ) (S:Finset (Fin (2*n)))
    (h:subsetPowerF (inversePairForm (fun i=>Real.sqrt (t i))) j S≠0):
    ∃ I:Finset (Fin n),S=pairCoords I:=by
  unfold subsetPowerF at h
  rw [gradeEmbed_at] at h
  split_ifs at h with hj
  · rw [inversePairForm_twoPower] at h
    by_contra! H
    have hh:∀ I:DetIndex n j,pairIndex I≠(⟨S,hj⟩:DetIndex (2*n) (2*j)):=by
      intro I he
      exact H I.val (congrArg Subtype.val he).symm
    rw [embedPaired_zero _ _ hh] at h
    exact h rfl
  · exact False.elim (h rfl)

theorem subsetTangent_sector (t:Fin n→ℝ) (j:ℕ) (x:PlaneFock n)
    (h:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (t i))) j) (gradeEmbed u)) x=0):
    ∀ (M:Finset (Fin (2*n))) (u:Form (2*n) 2),
      Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (t i))) j) (gradeEmbed u)) (subsetSector M x)=0:=by
  intro M u
  rw [←subsetSector_inner,subsetWedge_sector _ _ _ (subsetPowerF_paired_support t j),subsetSector_gradeEmbed]
  exact h _

end YangEvenCuts
