import YangEvenCuts.WedgeRayleigh

/-! Coordinate Hodge complement, including the sign and actual top
volume coefficient. The map is conjugate linear as in the manuscript. -/
namespace YangEvenCuts
open scoped BigOperators

def detComplement {d k l : ℕ} (h : k+l=d) (I : DetIndex d k) : DetIndex d l :=
  ⟨I.valᶜ, by rw [Finset.card_compl,I.property,Fintype.card_fin]; omega⟩

def detComplementEquiv {d k l : ℕ} (h : k+l=d) : DetIndex d k ≃ DetIndex d l where
  toFun := detComplement h
  invFun := detComplement (by omega)
  left_inv I := Subtype.ext (compl_compl I.val)
  right_inv I := Subtype.ext (compl_compl I.val)

theorem complement_disjoint {d k l : ℕ} (h : k+l=d) (I : DetIndex d k) :
    Disjoint I.val (detComplement h I).val := by
  exact Finset.disjoint_left.mpr (fun a ha hnot => (Finset.mem_compl.mp hnot) ha)

theorem complement_union {d k l : ℕ} (h : k+l=d) (I : DetIndex d k) :
    I.val ∪ (detComplement h I).val = Finset.univ := Finset.union_compl I.val

theorem disjoint_cover_complement {d k l : ℕ} (h : k+l=d)
    (I : DetIndex d k) (J : DetIndex d l) (hd : Disjoint I.val J.val)
    (hu : I.val ∪ J.val = Finset.univ) : J = detComplement h I := by
  apply Subtype.ext
  change J.val = I.valᶜ
  ext a
  simp only [Finset.mem_compl]
  constructor
  · exact fun hj hi => Finset.disjoint_left.mp hd hi hj
  · intro hi
    have hm : a ∈ I.val ∪ J.val := by rw [hu]; simp
    exact (Finset.mem_union.mp hm).resolve_left hi

noncomputable def hodge {d k l : ℕ} (h : k+l=d) (x : Form d k) : Form d l :=
  fun J => let I := (detComplementEquiv h).symm J
           shuffleSign I.val J.val * star (x I)

theorem hodge_at_complement {d k l : ℕ} (h : k+l=d) (x : Form d k) (I : DetIndex d k) :
    hodge h x (detComplement h I) =
      shuffleSign I.val (detComplement h I).val * star (x I) := by
  unfold hodge
  change shuffleSign ((detComplementEquiv h).symm ((detComplementEquiv h) I)).val
      (detComplement h I).val * star (x ((detComplementEquiv h).symm ((detComplementEquiv h) I))) = _
  rw [Equiv.symm_apply_apply]

theorem hodge_normSq {d k l : ℕ} (h : k+l=d) (x : Form d k) :
    normSq (hodge h x) = normSq x := by
  unfold normSq
  symm
  apply Fintype.sum_equiv (detComplementEquiv h)
  intro I
  change ‖x I‖^2 = ‖hodge h x (detComplement h I)‖^2
  rw [hodge_at_complement,norm_mul,shuffle_norm,one_mul,norm_star]

theorem hodge_unit {d k l : ℕ} (h : k+l=d) (x : Form d k) (hx : IsUnit x) :
    IsUnit (hodge h x) := by
  unfold IsUnit at *
  rwa [hodge_normSq]

theorem hodge_antilinear {d k l : ℕ} (h : k+l=d) (x : Form d k) (a : ℂ) :
    hodge h (fun I => a * x I) = fun J => star a * hodge h x J := by
  funext J
  simp only [hodge,star_mul]
  ring

theorem shuffleSign_sq {d : ℕ} (I J : Finset (Fin d)) :
    shuffleSign I J * shuffleSign I J = 1 := by
  unfold shuffleSign
  rw [← mul_pow]
  norm_num

/-- The top determinant-coordinate wedge coefficient is the exact Hodge
pairing, in the orientation supplied by the increasing volume. -/
theorem top_wedge_eq_inner_hodge {d k l : ℕ} (h : k+l=d) (x : Form d k) (y : Form d l) :
    topCoefficient (regrade h (wedge x y)) = inner (hodge h x) y := by
  classical
  let K : DetIndex d (k+l) := ⟨Finset.univ, by rw [Finset.card_univ,Fintype.card_fin,h]⟩
  have htop : topCoefficient (regrade h (wedge x y)) = wedge x y K := by
    subst d
    unfold topCoefficient regrade
    rw [Finset.sum_eq_single K]
    · intro J _ hne
      exfalso
      apply hne
      apply Subtype.ext
      exact Finset.eq_univ_of_card J.val (by simpa using J.property)
    · simp
  rw [htop]
  unfold wedge
  have hsum (I : DetIndex d k) :
      (∑ J : DetIndex d l, if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
        shuffleSign I.val J.val * x I * y J else 0) =
      shuffleSign I.val (detComplement h I).val * x I * y (detComplement h I) := by
    rw [Finset.sum_eq_single (detComplement h I)]
    · rw [if_pos ⟨complement_disjoint h I,complement_union h I⟩]
    · intro J _ hne
      apply if_neg
      intro hh
      exact hne (disjoint_cover_complement h I J hh.1 hh.2)
    · simp
  simp only [hsum]
  unfold inner
  apply Fintype.sum_equiv (detComplementEquiv h)
  intro I
  change _ = star (hodge h x (detComplement h I)) * y (detComplement h I)
  rw [hodge_at_complement,star_mul,star_star,star_shuffleSign]
  ring

theorem inner_conjugate_symmetry {d k : ℕ} (x y : Form d k) :
    star (inner x y) = inner y x := by
  unfold inner
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro I _
  simp [star_mul]

theorem top_wedge_variational {d k l : ℕ} (h : k+l=d) (x : Form d k) :
    (∀ y : Form d l, IsUnit y → ‖topCoefficient (regrade h (wedge x y))‖^2 ≤ normSq x) ∧
    ∃ y : Form d l, IsUnit y ∧ ‖topCoefficient (regrade h (wedge x y))‖^2 = normSq x := by
  have hv := inner_square_max (hodge h x) (by omega : l ≤ d)
  rw [hodge_normSq] at hv
  constructor
  · intro y hy
    rw [top_wedge_eq_inner_hodge, ← norm_star (inner (hodge h x) y),inner_conjugate_symmetry]
    exact hv.1 y hy
  · obtain ⟨y,hy,he⟩ := hv.2
    refine ⟨y,hy,?_⟩
    rw [top_wedge_eq_inner_hodge, ← norm_star (inner (hodge h x) y),inner_conjugate_symmetry]
    exact he

#print axioms top_wedge_variational
#print axioms hodge_normSq
#print axioms top_wedge_eq_inner_hodge
end YangEvenCuts
