import YangEvenCuts.TransportGaussianMoments
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable def transportHermiteCost (k:Fin 4):ℝ:=∫ x:ℝ,‖transportHermiteWeight k x‖ ∂gaussianReal 0 1
noncomputable def transportGaussianCost:ℝ:=1+∑ k:Fin 4,transportHermiteCost k

theorem transportHermiteCost_nonneg (k:Fin 4):0≤transportHermiteCost k:=integral_nonneg (fun _=>norm_nonneg _)
theorem transportGaussianCost_ge_one:1≤transportGaussianCost:=by
  unfold transportGaussianCost
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun k _=>transportHermiteCost_nonneg k))
theorem transportHermiteCost_le (k:Fin 4):transportHermiteCost k≤transportGaussianCost:=by
  have h:=Finset.single_le_sum (fun j _=>transportHermiteCost_nonneg j) (Finset.mem_univ k)
  unfold transportGaussianCost
  linarith

theorem transportCost_gaussian_line (S:Set (ℝ × ℝ)) (a b:ℝ) (k:Fin 4):
    TransportFourierCost S (fun p=>((a*p.1+b*p.2:ℝ):ℂ)^k.val*
      Complex.exp (-((a*p.1+b*p.2:ℝ):ℂ)^2/2)) transportGaussianCost:=by
  apply transportCost_mono _ (transportHermiteCost_le k)
  unfold transportHermiteCost
  apply transportCost_param (gaussianReal 0 1) (transportHermiteWeight k) (fun x:ℝ=>(a*x,b*x))
      (by fun_prop) (transportHermite_integrable k) S
  intro p _
  rw [←transportHermite_character k (a*p.1+b*p.2)]
  apply integral_congr_ae
  filter_upwards with x
  unfold transportCharacter
  congr 2
  push_cast
  ring
end YangEvenCuts
