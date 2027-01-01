import YangEvenCuts.SectorYangShift
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 550000
variable {ι:Type*} [DecidableEq ι]

noncomputable def sectorNormSq (S:Finset ι) (r:ℕ) (x:Finset ι→ℂ):ℝ:=
  ∑ I∈S.powersetCard r,‖x I‖^2

noncomputable def sectorMul (r:ℕ) (x y:Finset ι→ℂ) (K:Finset ι):ℂ:=
  ∑ I∈K.powersetCard r,x I*y (K\I)

theorem sectorNormSq_nonneg (S:Finset ι) (r:ℕ) (x:Finset ι→ℂ):0≤sectorNormSq S r x:=
  Finset.sum_nonneg (fun _ _=>sq_nonneg _)

theorem sector_sum_insert {A:Type*} [AddCommMonoid A] (S:Finset ι) (f:ι) (hf:f∉S)
    (r:ℕ) (F:Finset ι→A):
    (∑ I∈(insert f S).powersetCard (r+1),F I)=
      (∑ I∈S.powersetCard (r+1),F I)+(∑ I∈S.powersetCard r,F (insert f I)):=by
  rw [Finset.powersetCard_succ_insert hf]
  have hd:Disjoint (S.powersetCard (r+1)) ((S.powersetCard r).image (insert f)):=by
    apply Finset.disjoint_left.mpr
    intro I hI hI'
    have hIF:f∉I:=fun H=>hf ((Finset.mem_powersetCard.mp hI).1 H)
    obtain ⟨J,hJ,rfl⟩:=Finset.mem_image.mp hI'
    exact hIF (Finset.mem_insert_self _ _)
  rw [Finset.sum_union hd,Finset.sum_image]
  intro I hI J hJ h
  have hi:f∉I:=fun H=>hf ((Finset.mem_powersetCard.mp hI).1 H)
  have hj:f∉J:=fun H=>hf ((Finset.mem_powersetCard.mp hJ).1 H)
  have H:=congrArg (fun T:Finset ι=>T.erase f) h
  simpa [hi,hj] using H

theorem sectorNormSq_insert (S:Finset ι) (f:ι) (hf:f∉S) (r:ℕ) (x:Finset ι→ℂ):
    sectorNormSq (insert f S) (r+1) x=sectorNormSq S (r+1) x+sectorNormSq S r (fun I=>x (insert f I)):=by
  unfold sectorNormSq
  exact sector_sum_insert S f hf r _

theorem sectorNormSq_eq (S:Finset ι) (r:ℕ) (x y:Finset ι→ℂ)
    (h:∀ I∈S.powersetCard r,x I=y I):sectorNormSq S r x=sectorNormSq S r y:=by
  unfold sectorNormSq
  apply Finset.sum_congr rfl
  intro I hI
  rw [h I hI]

theorem sectorNormSq_over (S:Finset ι) (r:ℕ) (x:Finset ι→ℂ) (h:S.card<r):
    sectorNormSq S r x=0:=by
  have H:S.powersetCard r=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro I hI
    have H:=Finset.mem_powersetCard.mp hI
    have H2:=Finset.card_le_card H.1
    omega
  simp [sectorNormSq,H]

theorem sectorMul_insert (K:Finset ι) (f:ι) (hf:f∉K) (r:ℕ) (x y:Finset ι→ℂ):
    sectorMul (r+1) x y (insert f K)=
      sectorMul (r+1) x (fun I=>y (insert f I)) K+sectorMul r (fun I=>x (insert f I)) y K:=by
  unfold sectorMul
  rw [sector_sum_insert K f hf r]
  congr 1
  · apply Finset.sum_congr rfl
    intro I hI
    have hi:f∉I:=fun H=>hf ((Finset.mem_powersetCard.mp hI).1 H)
    have H:(insert f K)\I=insert f (K\I):=by ext z; simp [Finset.mem_sdiff,hi]; aesop
    rw [H]
  · apply Finset.sum_congr rfl
    intro I hI
    have hi:f∉I:=fun H=>hf ((Finset.mem_powersetCard.mp hI).1 H)
    have H:(insert f K)\(insert f I)=K\I:=by
      ext z
      by_cases hzf:z=f
      · subst z; simp [hf]
      · simp [Finset.mem_sdiff,hzf]
    rw [H]

theorem sectorNormSq_add (S:Finset ι) (r:ℕ) (x y:Finset ι→ℂ):
    sectorNormSq S r (fun I=>x I+y I)≤
      (Real.sqrt (sectorNormSq S r x)+Real.sqrt (sectorNormSq S r y))^2:=by
  let T:=S.powersetCard r
  have h:∑ I∈T,‖x I+y I‖^2≤∑ I∈T,(‖x I‖+‖y I‖)^2:=by
    apply Finset.sum_le_sum
    intro I hI
    gcongr
    exact norm_add_le _ _
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) T (fun I=>‖x I‖) (fun I=>‖y I‖)
  change (∑ I∈T,‖x I‖*‖y I‖)^2≤sectorNormSq S r x*sectorNormSq S r y at hcs
  have hnx:=sectorNormSq_nonneg S r x
  have hny:=sectorNormSq_nonneg S r y
  have hcs':∑ I∈T,‖x I‖*‖y I‖≤Real.sqrt (sectorNormSq S r x)*Real.sqrt (sectorNormSq S r y):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hnx,Real.sq_sqrt hny]
    exact hcs
  have H:∑ I∈T,(‖x I‖+‖y I‖)^2=sectorNormSq S r x+sectorNormSq S r y+2*∑ I∈T,‖x I‖*‖y I‖:=by
    unfold sectorNormSq
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro I hI
    ring
  rw [H] at h
  change sectorNormSq S r (fun I=>x I+y I)≤_
  calc
    _≤sectorNormSq S r x+sectorNormSq S r y+2*∑ I∈T,‖x I‖*‖y I‖:=h
    _≤sectorNormSq S r x+sectorNormSq S r y+2*(Real.sqrt (sectorNormSq S r x)*Real.sqrt (sectorNormSq S r y)):=by gcongr
    _=_:=by nlinarith only [Real.sq_sqrt hnx,Real.sq_sqrt hny]

end YangEvenCuts
