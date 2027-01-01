import YangEvenCuts.StartingMaxBound

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

noncomputable def startingReturn {d p:ℕ} (f:Form d p) (q:ℝ) : ℝ :=
  ∑ a∈Finset.range (p+1),q^(p-a)*(1-q)^a*contractionSectorPurity f a

theorem remainingPurity_regrade_congr {d p h a h' a':ℕ} (f:Form d p)
    (e:p=h+a) (e':p=h'+a') (hh:h=h') (ha:a=a') :
    remainingPurity (regrade e f)=remainingPurity (regrade e' f) := by
  subst h'; subst a'; rfl

theorem contractionSectorPurity_symm {d p:ℕ} (f:Form d p) (a:ℕ) (ha:a≤p) :
    contractionSectorPurity f a=contractionSectorPurity f (p-a) := by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le ha
  unfold contractionSectorPurity
  rw [dif_pos ha,dif_pos (by omega : a+b-a≤a+b)]
  rw [remainingPurity_swap,regrade_trans]
  apply remainingPurity_regrade_congr <;> omega

theorem startingReturn_symm {d p:ℕ} (f:Form d p) (q:ℝ) :
    startingReturn f q=startingReturn f (1-q) := by
  unfold startingReturn
  rw [← Finset.sum_range_reflect (fun a=>q^(p-a)*(1-q)^a*contractionSectorPurity f a) (p+1)]
  apply Finset.sum_congr rfl
  intro a ha
  have hap:a≤p:=by simpa using Finset.mem_range.mp ha
  rw [show p+1-1-a=p-a by omega,show p-(p-a)=a by omega,← contractionSectorPurity_symm f a hap]
  ring

theorem startingReturn_continuous {d p:ℕ} (f:Form d p) : Continuous (startingReturn f) := by
  unfold startingReturn
  apply continuous_finsetSum
  intro a _
  fun_prop

theorem physicalStartingState_returnPoly {d p:ℕ} (hp:p≤d) (f:Form d p)
    (u:ℝ) (hu:0≤u) (hu1:u<1) :
    ‖physicalStartingState (startingRatio u) f‖^2=startingReturn f (u^2) := by
  rw [physicalStartingState_norm hp,physicalRotationReturn_constant_polynomial]
  have h:=dilationG_startingRatio u hu hu1
  have hH:=startingAngleH_pos u hu hu1
  have he:startingRatio u/dilationG (startingRatio u)=u:=by
    rw [div_eq_mul_inv,h]
    unfold startingRatio
    field_simp [hH.ne']
  unfold startingReturn
  rw [he,h]
  apply Finset.sum_congr rfl
  intro a ha
  rw [pow_mul,pow_mul,show startingAngleH u^2=1-u^2 from Real.sq_sqrt (by nlinarith)]

theorem startingReturn_zeroSector {d p:ℕ} (f:Form d p) :
    contractionSectorPurity f 0=(normSq f)^2 := by
  unfold contractionSectorPurity
  rw [dif_pos (Nat.zero_le _)]
  let g:Form d (p-0+0):=regrade (by omega) f
  let E:DetIndex d 0:=⟨∅,Finset.card_empty⟩
  have hE (I:DetIndex d 0):I=E:=Subtype.ext (Finset.card_eq_zero.mp I.property)
  change remainingPurity g=_
  unfold remainingPurity
  rw [Finset.sum_eq_single E,Finset.sum_eq_single E]
  · unfold remainingGram
    have hc:=cutCoeff_total_normSq g
    have hc':(∑ K:DetIndex d (p-0),‖cutCoeff g K E‖^2)=normSq g:=by
      simpa [hE,Finset.sum_const, Fintype.card_unique] using hc
    simp only [Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_sum]
    rw [hc',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (normSq_nonneg _)]
    rfl
  · intro I _ hne; exact False.elim (hne (hE I))
  · simp
  · intro I _ hne; exact False.elim (hne (hE I))
  · simp

theorem startingReturn_one {d p:ℕ} (f:Form d p) :
    startingReturn f 1=(normSq f)^2 := by
  unfold startingReturn
  rw [Finset.sum_eq_single 0]
  · simp [startingReturn_zeroSector]
  · intro a _ ha; simp [ha]
  · simp

end YangEvenCuts
