import YangEvenCuts.SectorColorRebuild
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 700000
variable {n:ℕ}

theorem sector_pair_sign_right (I:Finset (Fin n)) (S:Finset (Fin (2*n))) (h:Disjoint S (pairCoords I)):
    shuffleSign S (pairCoords I)=1:=by
  have H:=shuffleSign_swap_mul S (pairCoords I) h
  rw [inversePlaneSign I S h.symm,mul_one,pairCoords_card] at H
  rw [show S.card*(2*I.card)=2*(S.card*I.card) by ring,pow_mul] at H
  norm_num at H
  exact H

theorem sector_sign_strip (X Y:Finset (Fin (2*n))) (h:Disjoint X Y):
    shuffleSign X Y=shuffleSign (subsetSingles X) (subsetSingles Y):=by
  have hu:=sectorFull_singles_union X
  have hv:=sectorFull_singles_union Y
  have hX:=sectorFull_disjoint_singles X
  have hY:=sectorFull_disjoint_singles Y
  have hd1:Disjoint (pairCoords (sectorFullPlanes X)) Y:=h.mono_left (sectorFull_pair_subset X)
  have hd2:Disjoint (subsetSingles X) (pairCoords (sectorFullPlanes Y)):=
    h.mono (Finset.filter_subset _ _) (sectorFull_pair_subset Y)
  calc
    _=shuffleSign (subsetSingles X∪pairCoords (sectorFullPlanes X)) Y:=by rw [hu]
    _=shuffleSign (subsetSingles X) Y:=by rw [shuffleSign_union_left _ _ _ hX,inversePlaneSign _ _ hd1,mul_one]
    _=shuffleSign (subsetSingles X) (subsetSingles Y∪pairCoords (sectorFullPlanes Y)):=by rw [hv]
    _=_:=by rw [shuffleSign_union_right _ _ _ hY,sector_pair_sign_right _ _ hd2,mul_one]

theorem sector_triple_sign_strip (X Y Z:Finset (Fin (2*n))) (hXY:Disjoint X Y) (hXZ:Disjoint X Z) (hYZ:Disjoint Y Z):
    shuffleSign X Y*shuffleSign (X∪Y) Z=
      shuffleSign (subsetSingles X) (subsetSingles Y)*shuffleSign (subsetSingles X∪subsetSingles Y) (subsetSingles Z):=by
  rw [sector_sign_strip X Y hXY,shuffleSign_union_left _ _ _ hXY,sector_sign_strip X Z hXZ,sector_sign_strip Y Z hYZ,
    shuffleSign_union_left (subsetSingles X) (subsetSingles Y) (subsetSingles Z) (hXY.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

end YangEvenCuts
