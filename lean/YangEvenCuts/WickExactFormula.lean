import YangEvenCuts.WickRegroup

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickForward_exact (b:ℝ) {a:ℕ} (v:Form (d+d) a) (u:Reused.Fk (WickLabel d)) :
    wickFock b (gradeEmbed v)*wickFock b u=
      ∑ I:Finset (WickLabel d),wickClosedWeight 1 b a I •
        wickFock b (wedgeFock (wickOrderedAnn I.sort (gradeEmbed v))
          (wickOrderedAnn (I.sort.map (wickPartner d)) u)) := by
  rw [wickCoefficient_product]
  exact wickCoefficient_regroup 1 b (wickWedgeBilinear b) v u

theorem wickInverse_exact (b:ℝ) {a:ℕ} (v:Form (d+d) a) (u:Reused.Fk (WickLabel d)) :
    wickFock b (wedgeFock (gradeEmbed v) u)=
      ∑ I:Finset (WickLabel d),wickClosedWeight (-1) b a I •
        (wickFock b (wickOrderedAnn I.sort (gradeEmbed v)) *
          wickFock b (wickOrderedAnn (I.sort.map (wickPartner d)) u)) := by
  rw [wickCoefficient_inverse]
  exact wickCoefficient_regroup (-1) b (wickProductBilinear b) v u

end
end YangEvenCuts
