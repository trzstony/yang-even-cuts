import YangEvenCuts.TransportHeatCharacteristic
namespace YangEvenCuts
open MeasureTheory
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

theorem transport_character_integrable (a b c:ℝ) (v:ℝ×ℝ):
    Integrable (fun u=>transportCharacter u v) (transportGaussianMeasure a b c):=by
  apply Integrable.of_bound (transportCharacter_continuous v).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun u=>le_of_eq (transportCharacter_norm u v))

variable {d:ℕ}
local notation "H" => Reused.Fk (Fin d)

theorem transport_volume_character_integrable (A B C V U Z:EndOp H) (x y z:H)
    (R S T D a b c:ℝ):
    Integrable (fun p=>transportVolumeSymbol A B C V U Z x y z R S T D (transportCharacter p))
      (transportGaussianMeasure a b c):=by
  simp only [transportVolumeSymbol_asFunctional,transportFunctional]
  exact integrable_finsetSum _ (fun i _=>(transport_character_integrable a b c _).const_mul _)

theorem transport_volume_character_expectation (A B C V U Z:EndOp H) (x y z:H)
    (R S T D a b c:ℝ):
    (∫ p,transportVolumeSymbol A B C V U Z x y z R S T D (transportCharacter p) ∂transportGaussianMeasure a b c)=
    transportVolumeSymbol A B C V U Z x y z R S T D (transportHeatSymbol (a^2) (b^2+c^2) (a*b) 1):=by
  simp only [transportVolumeSymbol_asFunctional,transportFunctional]
  rw [integral_finsetSum _ (fun i _=>(transport_character_integrable a b c _).const_mul _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul,←transport_heat_one_characteristic]

variable {n:ℕ}

theorem transport_raw_character_integrable (w:Form (2*n) 2) (x y z:PlaneFock n)
    (r s t:ℕ) (K a b c:ℝ) (p:ℤ×ℤ):
    Integrable (fun u=>transportTruncatedGrid w x y z r s t K (transportCharacter u) p)
      (transportGaussianMeasure a b c):=by
  classical
  unfold transportTruncatedGrid
  split_ifs
  · unfold transportRawGrid
    simp only [transportVolumeLinear_apply]
    exact transport_volume_character_integrable _ _ _ _ _ _ _ _ _ _ _ _ _ a b c
  · exact integrable_zero _ _ _

theorem transport_raw_character_expectation (w:Form (2*n) 2) (x y z:PlaneFock n)
    (r s t:ℕ) (K a b c:ℝ) (p:ℤ×ℤ):
    (∫ u,transportTruncatedGrid w x y z r s t K (transportCharacter u) p ∂transportGaussianMeasure a b c)=
    transportTruncatedGrid w x y z r s t K (transportHeatSymbol (a^2) (b^2+c^2) (a*b) 1) p:=by
  classical
  unfold transportTruncatedGrid
  split_ifs
  · unfold transportRawGrid
    simp only [transportVolumeLinear_apply]
    exact transport_volume_character_expectation _ _ _ _ _ _ _ _ _ _ _ _ _ a b c
  · simp
end YangEvenCuts
