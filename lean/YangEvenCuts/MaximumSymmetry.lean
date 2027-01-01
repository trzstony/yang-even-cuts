import YangEvenCuts.MaximumTransfer

/-! Exact permutation symmetry of the attained maximum for even slots. -/
namespace YangEvenCuts
open Set

theorem maxVolume_swap12 {d k l m:ℕ} (hk:k≤d) (hl:l≤d) (hm:m≤d)
    (he:Even k) (hf:Even l) : maxVolume d k l m=maxVolume d l k m := by
  have aux {a b:ℕ} (ha:a≤d) (hb:b≤d) (he:Even a) :
      maxVolume d a b m≤maxVolume d b a m := by
    obtain ⟨p,hp,hval⟩ := maxVolume_attained ha hb hm
    have hp' : ‖p.1‖=1 ∧ ‖p.2.1‖=1 ∧ ‖p.2.2‖=1 := by
      simpa [gradeUnitTriples] using hp
    rw [← hval]
    have h := maxVolume_upper hb ha hm p.2.1 p.1 p.2.2 hp'.2.1 hp'.1 hp'.2.2
    unfold fullVolumeAbs at *
    rw [fullVolume_swap12 (WithLp.ofLp p.1) (WithLp.ofLp p.2.1) (WithLp.ofLp p.2.2) he]
    exact h
  exact le_antisymm (aux hk hl he) (aux hl hk hf)

theorem maxVolume_swap23 {d k l m:ℕ} (hk:k≤d) (hl:l≤d) (hm:m≤d)
    (he:Even l) (hf:Even m) : maxVolume d k l m=maxVolume d k m l := by
  have aux {a b:ℕ} (ha:a≤d) (hb:b≤d) (he:Even a) :
      maxVolume d k a b≤maxVolume d k b a := by
    obtain ⟨p,hp,hval⟩ := maxVolume_attained hk ha hb
    have hp' : ‖p.1‖=1 ∧ ‖p.2.1‖=1 ∧ ‖p.2.2‖=1 := by
      simpa [gradeUnitTriples] using hp
    rw [← hval]
    have h := maxVolume_upper hk hb ha p.1 p.2.2 p.2.1 hp'.1 hp'.2.2 hp'.2.1
    unfold fullVolumeAbs at *
    rw [fullVolume_swap23 (WithLp.ofLp p.1) (WithLp.ofLp p.2.1) (WithLp.ofLp p.2.2) he]
    exact h
  exact le_antisymm (aux hl hm he) (aux hm hl hf)

end YangEvenCuts
