import YangEvenCuts.TransportRawGridBound
import YangEvenCuts.MaximumAttainment
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

noncomputable def transportRho (r s t:ℕ):ℝ:=
  maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t)/Real.sqrt (yang r s t)

theorem transportRho_one_le (r s t:ℕ):1≤transportRho r s t:=by
  unfold transportRho
  apply (le_div_iff₀ (Real.sqrt_pos.2 (yang_pos r s t))).2
  rw [one_mul]
  have h:=maxVolume_yang_lower r s t
  unfold maximalVolumeSq at h
  exact Real.sqrt_le_iff.mpr ⟨(maxVolume_pos r s t).le,h⟩

noncomputable def transportNeighbors (r s t:ℕ) (K:ℝ):Finset (ℤ×ℤ):=by
  classical
  exact (transportCenteredTriangle r s t).filter (transportAllowed (r+s+t) r s t K 10)

theorem transportNeighbors_zero (r s t:ℕ) (K:ℝ) (hK:0≤K):(0,0)∈transportNeighbors r s t K:=by
  classical
  unfold transportNeighbors
  rw [Finset.mem_filter]
  refine ⟨transportCenteredTriangle_valid r s t (0,0) (by omega) (by omega) (by omega),?_⟩
  unfold transportAllowed
  simp only [Int.cast_zero,abs_zero,add_zero]
  exact ⟨by positivity,by positivity,by positivity⟩

noncomputable def transportNeighborValue (r s t:ℕ) (p:ℤ×ℤ):ℝ:=
  let d:=transportCentersToNat r s t p
  transportRho d.1 d.2.1 d.2.2

noncomputable def transportRhoMax (r s t:ℕ) (K:ℝ) (hK:0≤K):ℝ:=
  ((transportNeighbors r s t K).image (transportNeighborValue r s t)).max'
    ((show (transportNeighbors r s t K).Nonempty from ⟨(0,0),transportNeighbors_zero r s t K hK⟩).image _)

theorem transportRhoMax_bound (r s t:ℕ) (K:ℝ) (hK:0≤K) (p:ℤ×ℤ)
    (hp:p∈transportNeighbors r s t K):transportNeighborValue r s t p≤transportRhoMax r s t K hK:=by
  unfold transportRhoMax
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)

theorem transportRhoMax_attained (r s t:ℕ) (K:ℝ) (hK:0≤K):
    ∃ p∈transportNeighbors r s t K,transportNeighborValue r s t p=transportRhoMax r s t K hK:=by
  unfold transportRhoMax
  exact Finset.mem_image.mp (Finset.max'_mem _ _)

theorem transportRhoMax_one_le (r s t:ℕ) (K:ℝ) (hK:0≤K):
    1≤transportRhoMax r s t K hK:=by
  obtain ⟨p,hp,he⟩:=transportRhoMax_attained r s t K hK
  rw [←he]
  exact transportRho_one_le _ _ _

theorem transport_neighborhood_volume_bound {n r s t:ℕ} {m₁ m₂:ℤ} {W₁ W₂ W₃ eps:ℝ}
    (H:TransportGridWindow n r s t m₁ m₂ W₁ W₂ W₃ eps) (K:ℝ) (hK:0≤K)
    (p:ℤ×ℤ) (hp:transportAllowed (r+s+t) r s t K 10 p)
    (h₁: |(p.1:ℝ)|≤W₁) (h₂: |(p.2:ℝ)|≤W₂) (h₃: |(p.1:ℝ)+(p.2:ℝ)|≤W₃):
    let d:=transportCentersToNat r s t p
    maxVolume (2*n) (2*d.1) (2*d.2.1) (2*d.2.2)≤
      transportRhoMax r s t K hK*Real.sqrt (yang d.1 d.2.1 d.2.2):=by
  dsimp only
  classical
  let d:=transportCentersToNat r s t p
  obtain ⟨hr,hs,ht,hn,hr0,hs0,ht0⟩:=transport_raw_grid_degrees H p h₁ h₂ h₃
  have hp':p∈transportNeighbors r s t K:=by
    unfold transportNeighbors
    apply Finset.mem_filter.mpr
    refine ⟨transportCenteredTriangle_valid r s t p (by omega) (by omega) (by omega),hp⟩
  have hh:=transportRhoMax_bound r s t K hK p hp'
  unfold transportNeighborValue transportRho at hh
  dsimp only at hh
  rw [hn] at hh
  exact (div_le_iff₀ (Real.sqrt_pos.2 (yang_pos _ _ _))).mp hh
end YangEvenCuts
