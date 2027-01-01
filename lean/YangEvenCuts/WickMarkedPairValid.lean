import YangEvenCuts.WickMarkedPower
import YangEvenCuts.WickMarkedResidualValid

namespace YangEvenCuts

theorem wickPairTokenWord_valid (s:ℕ) : WickTokenValid (wickPairTokenWord s) := by
  unfold WickTokenValid wickPairTokenWord
  constructor
  · rw [List.nodup_flatten]
    constructor
    · intro xs hx
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
      simp
    · rw [List.pairwise_ofFn]
      intro i j hij
      intro x hx hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with he|he <;> simp_all
  · intro i b
    rw [List.mem_flatten]
    refine ⟨[Sum.inr (i,false),Sum.inr (i,true)],List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    cases b <;> simp

end YangEvenCuts
