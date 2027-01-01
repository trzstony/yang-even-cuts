import YangEvenCuts.SkewNormalForm
import YangEvenCuts.CoordinateFrame

/-! Exact coefficient bridge between grade-two exterior forms and
complex skew-symmetric matrices, with the usual basis wedge convention. -/
namespace YangEvenCuts
open scoped Matrix BigOperators

def twoIndex {d : ℕ} (i j : Fin d) (h : i ≠ j) : DetIndex d 2 :=
  ⟨{i,j},Finset.card_pair h⟩

theorem twoIndex_swap {d : ℕ} (i j : Fin d) (h : i ≠ j) :
    twoIndex i j h = twoIndex j i h.symm := by
  apply Subtype.ext
  simp [twoIndex,Finset.pair_comm]

noncomputable def skewOfForm {d : ℕ} (w : Form d 2) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if h : i < j then w (twoIndex i j h.ne)
    else if h' : j < i then -w (twoIndex j i h'.ne) else 0

theorem skewOfForm_antisymm {d : ℕ} (w : Form d 2) (i j : Fin d) :
    skewOfForm w i j = -skewOfForm w j i := by
  rcases lt_trichotomy i j with h|h|h
  · simp [skewOfForm,h,h.not_gt]
  · subst j; simp [skewOfForm]
  · simp [skewOfForm,h,h.not_gt]

theorem skewOfForm_injective {d : ℕ} : Function.Injective (skewOfForm (d:=d)) := by
  intro x y h
  funext I
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp I.property
  have hh (i j : Fin d) (hlt : i < j) (hI : I.val = {i,j}) : x I = y I := by
    have e : I = twoIndex i j hlt.ne := Subtype.ext hI
    have H := congrFun (congrFun h i) j
    simpa [skewOfForm,hlt,← e] using H
  rcases lt_or_gt_of_ne hab with hl|hl
  · exact hh a b hl he
  · exact hh b a hl (by rw [he,Finset.pair_comm])

theorem skewOfForm_sum {d : ℕ} {ι : Type*} [Fintype ι] (w : ι → Form d 2) :
    skewOfForm (fun I => ∑ a, w a I) = ∑ a, skewOfForm (w a) := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [skewOfForm,h,Matrix.sum_apply]
  · subst j; simp [skewOfForm,Matrix.sum_apply]
  · simp [skewOfForm,h,h.not_gt,Matrix.sum_apply,Finset.sum_neg_distrib]

theorem skewOfForm_smul {d : ℕ} (w : Form d 2) (z : ℂ) :
    skewOfForm (fun I => z * w I) = z • skewOfForm w := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [skewOfForm,h,Matrix.smul_apply]
  · subst j; simp [skewOfForm,Matrix.smul_apply]
  · simp [skewOfForm,h,h.not_gt,Matrix.smul_apply]

/-- Increasing-degree-one wedge coefficient equals the usual 2×2 minor. -/
theorem wedge_one_one_coeff {d : ℕ} (x y : Form d 1) (i j : Fin d) (h : i < j) :
    wedge x y (twoIndex i j h.ne) =
      x (singletonIndex i) * y (singletonIndex j) - x (singletonIndex j) * y (singletonIndex i) := by
  classical
  unfold wedge
  rw [← (singletonEquiv d).sum_comp]
  have hsum (a : Fin d) :
      (∑ J : DetIndex d 1, if Disjoint (singletonIndex a).val J.val ∧
        (singletonIndex a).val ∪ J.val = (twoIndex i j h.ne).val then
        shuffleSign (singletonIndex a).val J.val * x (singletonIndex a) * y J else 0) =
      if a=i then x (singletonIndex i) * y (singletonIndex j)
      else if a=j then -(x (singletonIndex j) * y (singletonIndex i)) else 0 := by
    rw [← (singletonEquiv d).sum_comp]
    change (∑ b : Fin d, if Disjoint ({a} : Finset (Fin d)) {b} ∧
        ({a} : Finset (Fin d)) ∪ {b} = {i,j} then shuffleSign {a} {b} *
          x (singletonIndex a) * y (singletonIndex b) else 0) = _
    by_cases ha : a=i
    · subst a
      rw [if_pos rfl,Finset.sum_eq_single j]
      · simp [Finset.disjoint_singleton, h.ne,shuffleSign,Finset.filter_singleton,not_lt_of_ge h.le]
      · intro b _ hb
        have hh : ¬ (Disjoint ({i} : Finset (Fin d)) {b} ∧ ({i} : Finset (Fin d)) ∪ {b} = {i,j}) := by
          intro hc
          have hj : j ∈ ({i} : Finset (Fin d)) ∪ {b} := by rw [hc.2]; simp
          simpa [h.ne.symm,hb.symm] using hj
        rw [if_neg hh]
      · simp
    · by_cases ha' : a=j
      · subst a
        rw [if_neg ha,if_pos rfl,Finset.sum_eq_single i]
        · simp [Finset.disjoint_singleton,h.ne.symm,shuffleSign,Finset.filter_singleton,h,Finset.pair_comm]
        · intro b _ hb
          have hh : ¬ (Disjoint ({j} : Finset (Fin d)) {b} ∧ ({j} : Finset (Fin d)) ∪ {b} = {i,j}) := by
            intro hc
            have hi : i ∈ ({j} : Finset (Fin d)) ∪ {b} := by rw [hc.2]; simp
            simpa [h.ne,hb.symm] using hi
          rw [if_neg hh]
        · simp
      · rw [if_neg ha,if_neg ha']
        apply Finset.sum_eq_zero
        intro b _
        apply if_neg
        intro hh
        have ha'' : a ∈ ({i,j} : Finset (Fin d)) := by rw [← hh.2]; simp
        simpa [ha,ha'] using ha''
  change (∑ a : Fin d, ∑ J : DetIndex d 1, if Disjoint (singletonIndex a).val J.val ∧
        (singletonIndex a).val ∪ J.val = (twoIndex i j h.ne).val then
        shuffleSign (singletonIndex a).val J.val * x (singletonIndex a) * y J else 0) = _
  simp only [hsum]
  rw [Finset.sum_ite]
  have hfilter : (Finset.univ.filter (fun a : Fin d => a=i)) = {i} := by ext a; simp
  rw [hfilter]
  simp [h.ne,h.ne.symm,sub_eq_add_neg]

theorem skewOfForm_wedge_one_one {d : ℕ} (x y : Form d 1) (i j : Fin d) :
    skewOfForm (wedge x y) i j =
      x (singletonIndex i) * y (singletonIndex j) -
        x (singletonIndex j) * y (singletonIndex i) := by
  rcases lt_trichotomy i j with h|h|h
  · simp [skewOfForm,h,wedge_one_one_coeff]
  · subst j; simp [skewOfForm]
  · simp [skewOfForm,h,h.not_gt,wedge_one_one_coeff]

#print axioms skewOfForm_injective
#print axioms skewOfForm_wedge_one_one
end YangEvenCuts
