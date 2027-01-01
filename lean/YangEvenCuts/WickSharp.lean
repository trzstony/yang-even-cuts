import YangEvenCuts.WickOrderedAdjoint

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

/-- The coefficient sharp: conjugate scalars, reverse order, and exchange
creator and annihilator labels. -/
noncomputable def wickSharp (v:Reused.Fk (WickLabel d)) : Reused.Fk (WickLabel d) :=
  ∑ S:Finset (WickLabel d),star (v S) • wickExteriorWord (S.sort.reverse.map (wickPartner d))

theorem wickSharp_map (b:ℝ) (v:Reused.Fk (WickLabel d)) :
    wickFock b (wickSharp v)=star (wickFock b v) := by
  rw [wickSharp,map_sum,wickFock_apply,star_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [map_smul,wickExteriorWord_map,star_smul,wickWord_star,wickSharpWord,List.map_reverse]

end
end YangEvenCuts
