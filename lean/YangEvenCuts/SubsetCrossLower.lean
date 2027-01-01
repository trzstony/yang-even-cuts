import YangEvenCuts.SubsetCrossSupport
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}
noncomputable local instance (I:Finset (Fin (2*n))) : Decidable (subsetCross I) := Classical.propDecidable _

theorem subsetLower_basis_ordered (I:DetIndex (2*n) 2):
    twoFormLower (detBasis I)=physicalOrderedAnn I.val.sort:=by
  obtain ⟨a,b,hab,he⟩:=Finset.card_eq_two.mp I.property
  have H (i j:Fin (2*n)) (h:i<j) (hI:I.val={i,j}):
      twoFormLower (detBasis I)=physicalOrderedAnn I.val.sort:=by
    have hsort:I.val.sort=[i,j]:=by
      rw [hI,Finset.sort_insert]
      · simp
      · simpa using h.le
      · simpa using h.ne
    conv_lhs => rw [show I=twoIndex i j h.ne from Subtype.ext hI,twoFormLower_basis i j h]
    rw [hsort]
    simp [physicalOrderedAnn]
  rcases lt_or_gt_of_ne hab with h|h
  · exact H a b h he
  · exact H b a h (he.trans (Finset.pair_comm _ _))

theorem subsetLower_expansion (w:Form (2*n) 2):
    twoFormLower w=∑ I:DetIndex (2*n) 2,star (w I) • physicalOrderedAnn I.val.sort:=by
  conv_lhs => rw [detBasis_expansion w]
  rw [twoFormLower_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [twoFormLower_smul,subsetLower_basis_ordered]

noncomputable def subsetCrossForm (z:Form (2*n) 2):Form (2*n) 2:=
  fun I=>if subsetCross I.val then z I else 0

theorem subsetCrossLower_sum (t:Fin n→ℝ) (z:Form (2*n) 2) (j:ℕ):
    twoFormLower (subsetCrossForm z) (subsetQ t j)=
      ∑ I∈Finset.univ.filter (fun I:DetIndex (2*n) 2=>subsetCross I.val),
        star (z I) • physicalOrderedAnn I.val.sort (subsetQ t j):=by
  classical
  rw [subsetLower_expansion,LinearMap.sum_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I hI
  rw [LinearMap.smul_apply]
  unfold subsetCrossForm
  split_ifs <;> simp

theorem subsetCrossLower_norm (t:Fin n→ℝ) (z:Form (2*n) 2) (j:ℕ)
    (ht:∀ i,0≤t i) (he:0<subsetElem Finset.univ t j):
    ‖twoFormLower (subsetCrossForm z) (subsetQ t j)‖^2 ≤ normSq (subsetCrossForm z):=by
  classical
  rw [subsetCrossLower_sum]
  let s:=Finset.univ.filter (fun I:DetIndex (2*n) 2=>subsetCross I.val)
  let f:=fun I:DetIndex (2*n) 2=>star (z I) • physicalOrderedAnn I.val.sort (subsetQ t j)
  change ‖∑ I∈s,f I‖^2≤_
  have H: ∀ I∈s,∀ J∈s,I≠J→Inner.inner ℂ (f I) (f J)=0:=by
    intro I hi J hj hne
    unfold f
    rw [inner_smul_left,inner_smul_right,subsetCross_ann_orthogonal t j I J (Finset.mem_filter.mp hi).2 hne,mul_zero,mul_zero]
  have hn:‖∑ I∈s,f I‖^2=∑ I∈s,‖f I‖^2:=by
    have he: Inner.inner ℂ (∑ I∈s,f I) (∑ I∈s,f I)=∑ I∈s,Inner.inner ℂ (f I) (f I):=by
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro I hi
      rw [inner_sum,Finset.sum_eq_single I]
      · intro J hj hne
        exact H I hi J hj hne.symm
      · exact fun h=>False.elim (h hi)
    have hh:=congrArg Complex.re he
    rw [Complex.re_sum] at hh
    have hnorm (x:PlaneFock n):(Inner.inner ℂ x x).re=‖x‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) x
    simpa only [hnorm] using hh
  rw [hn]
  have hs: normSq (subsetCrossForm z)=∑ I∈s,‖z I‖^2:=by
    unfold normSq s subsetCrossForm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro I hi
    split_ifs <;> simp [Complex.sq_norm]
  rw [hs]
  apply Finset.sum_le_sum
  intro I hi
  unfold f
  rw [norm_smul,norm_star,mul_pow]
  have hu:=subsetCross_ann_norm (subsetQ t j) I.val
  rw [subsetQ_norm t ht j he,one_pow] at hu
  exact mul_le_of_le_one_right (sq_nonneg _) hu

end YangEvenCuts
