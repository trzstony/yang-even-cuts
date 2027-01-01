import YangEvenCuts.SubsetOneBodyDiagonal
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 650000
variable {n:ℕ}

noncomputable def subsetCoordEquiv (n:ℕ):(Bool×Fin n)≃Fin (2*n):=
  Equiv.ofBijective (fun p=>coord p.1 p.2) ⟨fun a b h=>Prod.ext (coord_eq_tags h).1 (coord_eq_tags h).2,
    fun k=>by obtain ⟨b,i,h⟩:=inverseCoord_surj k; exact ⟨(b,i),h⟩⟩

noncomputable def subsetMate (k:Fin (2*n)):Fin (2*n):=
  coord (!((subsetCoordEquiv n).symm k).1) ((subsetCoordEquiv n).symm k).2

theorem subsetMate_coord (b:Bool) (i:Fin n):subsetMate (coord b i)=coord (!b) i:=by
  have H:(subsetCoordEquiv n) (b,i)=coord b i:=rfl
  unfold subsetMate
  rw [←H,Equiv.symm_apply_apply]

theorem subsetMate_involutive (k:Fin (2*n)):subsetMate (subsetMate k)=k:=by
  obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
  rw [subsetMate_coord,subsetMate_coord]
  cases b <;> rfl

theorem subsetMate_ne (k:Fin (2*n)):subsetMate k≠k:=by
  obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
  rw [subsetMate_coord]
  intro h
  have H:(!b)=b:=(coord_eq_tags h).1
  cases b <;> contradiction

theorem subsetMate_mem_pair (I:Finset (Fin n)) (k:Fin (2*n)):
    subsetMate k∈pairCoords I ↔ k∈pairCoords I:=by
  obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
  rw [subsetMate_coord,coord_mem,coord_mem]

noncomputable def subsetSingles (S:Finset (Fin (2*n))):Finset (Fin (2*n)):=
  S.filter (fun k=>subsetMate k∉S)

theorem subsetSingles_paired (I:Finset (Fin n)):subsetSingles (pairCoords I)=∅:=by
  ext k
  simp only [subsetSingles,Finset.mem_filter,Finset.notMem_empty,subsetMate_mem_pair]
  tauto

theorem subset_transfer_support (t:Fin n→ℝ) (j:ℕ) (a b:Fin (2*n)) (hne:a≠b)
    (S:Finset (Fin (2*n))) (h:(Reused.cre a (Reused.ann b (subsetQ t j))) S≠0):
    a∈S ∧ b∉S ∧ ∃ I:Finset (Fin n),pairCoords I=insert b (S.erase a):=by
  rw [Reused.cre_apply] at h
  split_ifs at h with ha
  · rw [Reused.ann_apply] at h
    split_ifs at h with hb
    · simp at h
    · refine ⟨ha,fun H=>hb (Finset.mem_erase.mpr ⟨hne.symm,H⟩),?_⟩
      by_contra! H
      rw [subsetQ_nonpaired _ _ _ H,mul_zero,mul_zero] at h
      exact h rfl
  · exact False.elim (h rfl)

theorem subset_transfer_singles (t:Fin n→ℝ) (j:ℕ) (a b:Fin (2*n)) (hne:a≠b)
    (S:Finset (Fin (2*n))) (h:(Reused.cre a (Reused.ann b (subsetQ t j))) S≠0):
    subsetSingles S={a,subsetMate b} ∧ a≠subsetMate b:=by
  obtain ⟨ha,hb,I,hI⟩:=subset_transfer_support t j a b hne S h
  let T:=insert b (S.erase a)
  change pairCoords I=T at hI
  have hpaired (k:Fin (2*n)):subsetMate k∈T ↔ k∈T:=by rw [←hI]; exact subsetMate_mem_pair I k
  have haT:a∉T:=by simp [T,hne]
  have hbT:b∈T:=Finset.mem_insert_self _ _
  have hmaT:subsetMate a∉T:=fun H=>haT ((hpaired a).mp H)
  have hmbT:subsetMate b∈T:=(hpaired b).mpr hbT
  have hmbne:a≠subsetMate b:=fun H=>haT (H ▸ hmbT)
  have hma:subsetMate a∉S:=by
    intro H
    apply hmaT
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨subsetMate_ne a,H⟩)
  have hmb:subsetMate b∈S:=by
    rcases Finset.mem_insert.mp hmbT with H|H
    · exact False.elim (subsetMate_ne b H)
    · exact Finset.mem_of_mem_erase H
  refine ⟨?_,hmbne⟩
  ext k
  simp only [subsetSingles,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hh
    by_cases hka:k=a
    · exact Or.inl hka
    · right
      have hkT:k∈T:=Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hka,hh.1⟩)
      have hmk:subsetMate k∈T:=(hpaired k).mpr hkT
      rcases Finset.mem_insert.mp hmk with H|H
      · rw [←H,subsetMate_involutive]
      · exact False.elim (hh.2 (Finset.mem_of_mem_erase H))
  · rintro (rfl|rfl)
    · exact ⟨ha,hma⟩
    · rw [subsetMate_involutive]
      exact ⟨hmb,hb⟩

end YangEvenCuts
