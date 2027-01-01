import YangEvenCuts.PairedEmbedding

/-! Paired-wedge signs: each crossing of two whole planes contributes
four coordinate inversions and is therefore even. -/
namespace YangEvenCuts

def coord {n : ℕ} (b : Bool) (i : Fin n) : Fin (2*n) :=
  if b then oddCoord i else evenCoord i

theorem coord_injective (n : ℕ) (b : Bool) : Function.Injective (coord (n := n) b) := by
  cases b
  · exact evenCoord_injective n
  · exact oddCoord_injective n

theorem coord_eq_tags {n : ℕ} {a b : Bool} {i j : Fin n} (h : coord a i = coord b j) :
    a = b ∧ i = j := by
  cases a <;> cases b
  · exact ⟨rfl, evenCoord_injective n h⟩
  · exact False.elim (even_ne_odd i j h)
  · exact False.elim (even_ne_odd j i h.symm)
  · exact ⟨rfl, oddCoord_injective n h⟩

theorem coord_lt_iff_of_ne {n : ℕ} (a b : Bool) (i j : Fin n) (hne : i ≠ j) :
    coord a i < coord b j ↔ i < j := by
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  cases a <;> cases b <;> simp only [coord, Bool.false_eq_true, if_false, if_true,
      Fin.lt_def, evenCoord, oddCoord] <;> omega

theorem coord_mem {n : ℕ} (a : Bool) (i : Fin n) (I : Finset (Fin n)) :
    coord a i ∈ pairCoords I ↔ i ∈ I := by
  cases a
  · exact even_mem_pairCoords
  · exact odd_mem_pairCoords

theorem pairCoords_exists_coord {n : ℕ} {I : Finset (Fin n)} {x : Fin (2*n)}
    (hx : x ∈ pairCoords I) : ∃ b : Bool, ∃ i ∈ I, x = coord b i := by
  rcases Finset.mem_union.mp hx with he | ho
  · obtain ⟨i, hi, h⟩ := Finset.mem_image.mp he
    exact ⟨false, i, hi, h.symm⟩
  · obtain ⟨i, hi, h⟩ := Finset.mem_image.mp ho
    exact ⟨true, i, hi, h.symm⟩

abbrev PlaneInv {n : ℕ} (I J : Finset (Fin n)) :=
  {p : Fin n × Fin n // p ∈ (I.product J).filter (fun ij => ij.2 < ij.1)}

abbrev CoordInv {n : ℕ} (I J : Finset (Fin n)) :=
  {p : Fin (2*n) × Fin (2*n) //
    p ∈ ((pairCoords I).product (pairCoords J)).filter (fun ij => ij.2 < ij.1)}

def invMap {n : ℕ} {I J : Finset (Fin n)} (h : Disjoint I J) :
    (Bool × Bool) × PlaneInv I J → CoordInv I J := fun z =>
  let p := z.2.val
  ⟨(coord z.1.1 p.1, coord z.1.2 p.2), by
    have hp := Finset.mem_filter.mp z.2.property
    have hmem := Finset.mem_product.mp hp.1
    have he : p.2 ≠ p.1 := by
      intro he
      exact Finset.disjoint_left.mp h hmem.1 (he ▸ hmem.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(coord_mem _ _ _).mpr hmem.1, (coord_mem _ _ _).mpr hmem.2⟩,
      (coord_lt_iff_of_ne _ _ _ _ he).mpr hp.2⟩⟩

theorem invMap_bijective {n : ℕ} {I J : Finset (Fin n)} (h : Disjoint I J) :
    Function.Bijective (invMap h) := by
  constructor
  · intro a b he
    have hval := congrArg Subtype.val he
    have h₁ := coord_eq_tags (congrArg Prod.fst hval)
    have h₂ := coord_eq_tags (congrArg Prod.snd hval)
    exact Prod.ext (Prod.ext h₁.1 h₂.1) (Subtype.ext (Prod.ext h₁.2 h₂.2))
  · intro z
    have hz := Finset.mem_filter.mp z.property
    have hm := Finset.mem_product.mp hz.1
    obtain ⟨a, i, hi, ha⟩ := pairCoords_exists_coord hm.1
    obtain ⟨b, j, hj, hb⟩ := pairCoords_exists_coord hm.2
    have hne : j ≠ i := by
      intro hh
      exact Finset.disjoint_left.mp h hi (hh ▸ hj)
    have hjlt : j < i := (coord_lt_iff_of_ne b a j i hne).mp (by
      rw [← ha, ← hb]
      exact hz.2)
    let p : PlaneInv I J := ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hjlt⟩⟩
    refine ⟨((a,b),p), Subtype.ext ?_⟩
    exact Prod.ext ha.symm hb.symm

theorem pair_inversion_card {n : ℕ} (I J : Finset (Fin n)) (h : Disjoint I J) :
    (((pairCoords I).product (pairCoords J)).filter (fun ij => ij.2 < ij.1)).card =
      4*((I.product J).filter (fun ij => ij.2 < ij.1)).card := by
  classical
  let e := Equiv.ofBijective (invMap h) (invMap_bijective h)
  have hc := Fintype.card_congr e
  have hprod : Fintype.card ((Bool×Bool) × PlaneInv I J) =
      4*((I.product J).filter (fun ij => ij.2 < ij.1)).card := by
    change Fintype.card ((Bool×Bool) × ↑((I.product J).filter _)) = _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe]
    simp
  rw [hprod] at hc
  change 4*((I.product J).filter _).card =
      Fintype.card ↑(((pairCoords I).product (pairCoords J)).filter _) at hc
  rw [Fintype.card_coe] at hc
  exact hc.symm

theorem pair_shuffleSign {n : ℕ} (I J : Finset (Fin n)) (h : Disjoint I J) :
    shuffleSign (pairCoords I) (pairCoords J) = 1 := by
  unfold shuffleSign
  rw [pair_inversion_card I J h, pow_mul]
  norm_num

#print axioms pair_inversion_card
#print axioms pair_shuffleSign
end YangEvenCuts
