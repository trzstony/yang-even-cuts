import YangEvenCuts.PhysicalTrace
import Mathlib.GroupTheory.Perm.Fin

/-! The shuffle sign relating the ordered particle cut to the determinant
wedge. First identify the sign of the permutation of two increasing lists
with exactly the cross-inversion count used by shuffleSign. -/
namespace YangEvenCuts
open scoped BigOperators

def tupleInversions {d k : ℕ} (T : TensorIndex d k) : Finset (Σ _ : Fin k, Fin k) :=
  (Equiv.Perm.finPairsLT k).filter (fun p => T p.1 < T p.2)

theorem permPhase_inversions {d k : ℕ} (I : DetIndex d k) (σ : Equiv.Perm (Fin k)) :
    permPhase σ = (-1 : ℂ) ^ (tupleInversions (detTuple I σ)).card := by
  classical
  have he : Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul π i j hij ih =>
      rw [Equiv.Perm.sign_mul,Equiv.Perm.signAux_mul,ih,
        Equiv.Perm.sign_swap hij,Equiv.Perm.signAux_swap hij]
  have hs : Equiv.Perm.signAux σ =
      (-1 : ℤˣ) ^ (tupleInversions (detTuple I σ)).card := by
    unfold Equiv.Perm.signAux tupleInversions
    rw [← Finset.prod_const,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    have hne : σ p.1 ≠ σ p.2 := fun h => (Equiv.Perm.mem_finPairsLT.mp hp).ne (σ.injective h).symm
    have ht : detTuple I σ p.1 < detTuple I σ p.2 ↔ σ p.1 ≤ σ p.2 := by
      change I.val.orderEmbOfFin I.property (σ p.1) < I.val.orderEmbOfFin I.property (σ p.2) ↔ _
      rw [OrderEmbedding.lt_iff_lt]
      exact ⟨le_of_lt,fun h => lt_of_le_of_ne h hne⟩
    simp [ht]
  rw [permPhase,he,hs]
  push_cast
  norm_num

theorem append_sorted_injective {d k l : ℕ} (c : DisjointCut d k l) :
    Function.Injective (Fin.append (detTuple c.val.1 1) (detTuple c.val.2 1)) := by
  rw [Fin.append_injective_iff]
  refine ⟨detTuple_injective_factors _ _,detTuple_injective_factors _ _,?_⟩
  intro i j h
  have hi := c.val.1.val.orderEmbOfFin_mem c.val.1.property i
  have hj := c.val.2.val.orderEmbOfFin_mem c.val.2.property j
  change c.val.1.val.orderEmbOfFin c.val.1.property i =
    c.val.2.val.orderEmbOfFin c.val.2.property j at h
  exact Finset.disjoint_left.mp c.property hi (h.symm ▸ hj)

theorem append_sorted_image {d k l : ℕ} (c : DisjointCut d k l) :
    Finset.univ.image (Fin.append (detTuple c.val.1 1) (detTuple c.val.2 1)) =
      (cutUnion c).val := by
  ext a
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    refine Fin.addCases (fun i => ?_) (fun j => ?_) p
    · rw [Fin.append_left]
      exact Finset.mem_union_left _ (c.val.1.val.orderEmbOfFin_mem c.val.1.property i)
    · rw [Fin.append_right]
      exact Finset.mem_union_right _ (c.val.2.val.orderEmbOfFin_mem c.val.2.property j)
  · intro h
    rcases Finset.mem_union.mp h with hi | hj
    · have hr : a ∈ Finset.univ.image (detTuple c.val.1 1) := by rwa [detTuple_image]
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp hr
      exact Finset.mem_image.mpr ⟨Fin.castAdd l i,Finset.mem_univ _,by rwa [Fin.append_left]⟩
    · have hr : a ∈ Finset.univ.image (detTuple c.val.2 1) := by rwa [detTuple_image]
      obtain ⟨j,_,he⟩ := Finset.mem_image.mp hr
      exact Finset.mem_image.mpr ⟨Fin.natAdd k j,Finset.mem_univ _,by rwa [Fin.append_right]⟩

theorem append_sorted_detTuple {d k l : ℕ} (c : DisjointCut d k l) :
    ∃ σ : Equiv.Perm (Fin (k+l)), detTuple (cutUnion c) σ =
      Fin.append (detTuple c.val.1 1) (detTuple c.val.2 1) := by
  obtain ⟨K,σ,hσ⟩ := tuple_det_exists _ (append_sorted_injective c)
  have hK : K = cutUnion c := by
    apply Subtype.ext
    rw [← detTuple_image K σ,hσ,append_sorted_image]
  subst K
  exact ⟨σ,hσ⟩

/-- The only inversions of two increasing determinant lists are between
a position in the first list and one in the second list. -/
theorem append_sorted_inversions {d k l : ℕ} (c : DisjointCut d k l) :
    (tupleInversions (Fin.append (detTuple c.val.1 1) (detTuple c.val.2 1))).card =
      ((c.val.1.val.product c.val.2.val).filter (fun p => p.2 < p.1)).card := by
  classical
  let x := detTuple c.val.1 1
  let y := detTuple c.val.2 1
  let T := Fin.append x y
  have hx : StrictMono x := (c.val.1.val.orderEmbOfFin c.val.1.property).strictMono
  have hy : StrictMono y := (c.val.2.val.orderEmbOfFin c.val.2.property).strictMono
  have cross (p : Σ _ : Fin (k+l), Fin (k+l)) (hp : p ∈ tupleInversions T) :
      ∃ i : Fin k, ∃ j : Fin l, p.1 = Fin.natAdd k j ∧ p.2 = Fin.castAdd l i := by
    rcases p with ⟨a,b⟩
    have h := Finset.mem_filter.mp hp
    have hlt : b < a := Equiv.Perm.mem_finPairsLT.mp h.1
    have hinv : T a < T b := h.2
    by_cases ha : a.val < k
    · have hb : b.val < k := by omega
      let a' : Fin k := ⟨a.val,ha⟩
      let b' : Fin k := ⟨b.val,hb⟩
      have haeq : a = Fin.castAdd l a' := Fin.ext rfl
      have hbeq : b = Fin.castAdd l b' := Fin.ext rfl
      rw [haeq,hbeq] at hinv
      have h' : x a' < x b' := by simpa [T,Fin.append_left] using hinv
      exact False.elim ((hx (show b' < a' from hlt)).not_gt h')
    · let a' : Fin l := ⟨a.val-k,by omega⟩
      have haeq : a = Fin.natAdd k a' := Fin.ext (by dsimp [a']; omega)
      by_cases hb : b.val < k
      · let b' : Fin k := ⟨b.val,hb⟩
        exact ⟨b',a',haeq,Fin.ext rfl⟩
      · let b' : Fin l := ⟨b.val-k,by omega⟩
        have hbeq : b = Fin.natAdd k b' := Fin.ext (by dsimp [b']; omega)
        rw [haeq,hbeq] at hinv
        have h' : y a' < y b' := by simpa [T,Fin.append_right] using hinv
        have hh : b' < a' := by
          change b.val-k < a.val-k
          have hv : b.val < a.val := hlt
          omega
        exact False.elim ((hy hh).not_gt h')
  apply Finset.card_bij (fun p _ => (T p.2,T p.1))
  · intro p hp
    obtain ⟨i,j,ha,hb⟩ := cross p hp
    have hp' := (Finset.mem_filter.mp hp).2
    rw [ha,hb] at hp' ⊢
    simp only [T,Fin.append_left,Fin.append_right] at hp' ⊢ 
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨c.val.1.val.orderEmbOfFin_mem c.val.1.property i,
       c.val.2.val.orderEmbOfFin_mem c.val.2.property j⟩,
      by simpa [T,Fin.append_left,Fin.append_right] using hp'⟩
  · intro p hp q hq he
    have hinj : Function.Injective T := append_sorted_injective c
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    have h := hinj h1
    have h' := hinj h2
    cases p; cases q; simp_all
  · intro p hp
    obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hm
    have hi' : p.1 ∈ Finset.univ.image x := by rw [show x = detTuple c.val.1 1 by rfl,detTuple_image]; exact hi
    have hj' : p.2 ∈ Finset.univ.image y := by rw [show y = detTuple c.val.2 1 by rfl,detTuple_image]; exact hj
    obtain ⟨i,_,hi''⟩ := Finset.mem_image.mp hi'
    obtain ⟨j,_,hj''⟩ := Finset.mem_image.mp hj'
    refine ⟨⟨Fin.natAdd k j,Fin.castAdd l i⟩, ?_,?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Equiv.Perm.mem_finPairsLT.mpr (show Fin.castAdd l i < Fin.natAdd k j by simp [Fin.lt_def]; omega),?_⟩
      change T (Fin.natAdd k j) < T (Fin.castAdd l i)
      simpa [T,Fin.append_left,Fin.append_right,hi'',hj''] using hlt
    · simp [T,Fin.append_left,Fin.append_right,hi'',hj'']

theorem append_sorted_phase {d k l : ℕ} (c : DisjointCut d k l)
    (σ : Equiv.Perm (Fin (k+l))) (hσ : detTuple (cutUnion c) σ =
      Fin.append (detTuple c.val.1 1) (detTuple c.val.2 1)) :
    permPhase σ = shuffleSign c.val.1.val c.val.2.val := by
  rw [permPhase_inversions (cutUnion c) σ,hσ,append_sorted_inversions c]
  rfl

#print axioms append_sorted_phase
end YangEvenCuts
