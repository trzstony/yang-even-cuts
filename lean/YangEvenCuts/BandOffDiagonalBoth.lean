import YangEvenCuts.BandOffDiagonal
import YangEvenCuts.BandAdjoint

/-! Exponential decay in both block directions, for both A and A†. -/
namespace YangEvenCuts
open scoped BigOperators
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem alLetter_star (A : EndOp E) (u:Bool) : star (alLetter A u)=alLetter A (!u) := by
  cases u <;> simp [alLetter]

theorem bandBlock_exp_lower (A : EndOp E) (j k:ℕ) (hk:1≤k) (hj:k+2≤j)
    (hIter : ∀ v : List Bool, ∀ y : E, ‖alIter A v y‖≤2^v.length*‖y‖)
    (u:Bool) (x:gramBand A (j:ℝ)) :
    ‖bandBlock A k j (alLetter A u) x‖≤80*Real.exp (-decayRate*((j:ℝ)-(k:ℝ)))*‖x‖ := by
  apply adjoint_bound_transfer (bandBlock A k j (alLetter A u)) _ (by positivity)
  intro y
  rw [bandBlock_adjoint,alLetter_star]
  exact bandBlock_exp_upper A k j hk hj hIter (!u) y

#print axioms bandBlock_exp_lower
end
end YangEvenCuts
