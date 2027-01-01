import YangEvenCuts.WickSortedSubset

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickClosedWeight (s:ℂ) (b:ℝ) (a:ℕ) (I:Finset (WickLabel d)) : ℂ :=
    s^I.card * (-1:ℂ)^(I.card*(a-I.card)+I.card.choose 2) * wickDeleteWeight b I.sort

theorem wickCross_sorted_closed (s:ℂ) (b:ℝ) (B:WickBilinear d) (S T:Finset (WickLabel d)) :
    wickCrossScaled s b (fun X Y=>B (wickExteriorWord X) (wickExteriorWord Y)) S.sort T.sort =
      ∑ I:Finset (WickLabel d),wickClosedWeight s b S.card I •
        B (wickOrderedAnn I.sort (fockDelta S))
          (wickOrderedAnn (I.sort.map (wickPartner d)) (fockDelta T)) := by
  classical
  rw [wickCrossScaled_powerset s b _ (S.sort (·≤·)) (T.sort (·≤·)) (Finset.sort_nodup _ _)]
  have he:(S.sort (·≤·)).toFinset=S:=by ext i; simp
  rw [he]
  let f:=fun I:Finset (WickLabel d)=>wickClosedWeight s b S.card I •
        B (wickOrderedAnn I.sort (fockDelta S))
          (wickOrderedAnn (I.sort.map (wickPartner d)) (fockDelta T))
  calc
    _ = ∑ I∈S.powerset,f I:=by
      apply Finset.sum_congr rfl
      intro I hI
      exact wickSubsetTerm_sorted s b B S T I (Finset.mem_powerset.mp hI)
    _ = ∑ I:Finset (WickLabel d),f I:=by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro I _ hI
      have hh:=wickOrderedAnn_not_subset S I (fun h=>hI (Finset.mem_powerset.mpr h))
      simp [f,hh]

set_option maxHeartbeats 800000 in
theorem wickCoefficient_regroup (s:ℂ) (b:ℝ) (B:WickBilinear d) {a:ℕ}
    (v:Form (d+d) a) (u:Reused.Fk (WickLabel d)) :
    wickCoefficientCross s b (fun X Y=>B (wickExteriorWord X) (wickExteriorWord Y)) (gradeEmbed v) u =
      ∑ I:Finset (WickLabel d),wickClosedWeight s b a I •
        B (wickOrderedAnn I.sort (gradeEmbed v))
          (wickOrderedAnn (I.sort.map (wickPartner d)) u) := by
  classical
  rw [wickCoefficientCross]
  simp only [wickCross_sorted_closed,Finset.smul_sum]
  have he (S T:Finset (WickLabel d)) (I:Finset (WickLabel d)) :
      (gradeEmbed v S*u T) • (wickClosedWeight s b S.card I •
        B (wickOrderedAnn I.sort (fockDelta S)) (wickOrderedAnn (I.sort.map (wickPartner d)) (fockDelta T))) =
      wickClosedWeight s b a I • ((gradeEmbed v S*u T) •
        B (wickOrderedAnn I.sort (fockDelta S)) (wickOrderedAnn (I.sort.map (wickPartner d)) (fockDelta T))) := by
    by_cases h:S.card=a
    · rw [h,smul_comm]
    · rw [gradeEmbed_support v S h,zero_mul,zero_smul,zero_smul,smul_zero]
  simp only [he]
  have hswap:
      (∑ S:Finset (WickLabel d),∑ T:Finset (WickLabel d),∑ I:Finset (WickLabel d),
        wickClosedWeight s b a I • ((gradeEmbed v S*u T) •
          B (wickOrderedAnn I.sort (fockDelta S)) (wickOrderedAnn (I.sort.map (wickPartner d)) (fockDelta T)))) =
      ∑ I:Finset (WickLabel d),∑ S:Finset (WickLabel d),∑ T:Finset (WickLabel d),
        wickClosedWeight s b a I • ((gradeEmbed v S*u T) •
          B (wickOrderedAnn I.sort (fockDelta S)) (wickOrderedAnn (I.sort.map (wickPartner d)) (fockDelta T))) := by
    have hinner : ∀ S:Finset (WickLabel d), (∑ T:Finset (WickLabel d),∑ I:Finset (WickLabel d),
        wickClosedWeight s b a I • ((gradeEmbed v S*u T) •
          B (wickOrderedAnn I.sort (fockDelta S)) (wickOrderedAnn (I.sort.map (wickPartner d)) (fockDelta T)))) =
        ∑ I:Finset (WickLabel d),∑ T:Finset (WickLabel d),
        wickClosedWeight s b a I • ((gradeEmbed v S*u T) •
          B (wickOrderedAnn I.sort (fockDelta S)) (wickOrderedAnn (I.sort.map (wickPartner d)) (fockDelta T))) := by
      intro S; exact Finset.sum_comm
    simp only [hinner]
    exact Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl
  intro I _
  simp only [←Finset.smul_sum]
  congr 1
  rw [wickOrderedAnn_linear (I.sort (·≤·)) (gradeEmbed v),wickOrderedAnn_linear ((I.sort (·≤·)).map (wickPartner d)) u,map_sum]
  simp only [LinearMap.sum_apply,map_sum,LinearMap.smul_apply,map_smul,smul_smul]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro T _
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_comm (u T) (gradeEmbed v S)]

end
end YangEvenCuts
