import YangEvenCuts.PairAffineSupport
import YangEvenCuts.WickExpectationProduct

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n:ℕ}

noncomputable def planeOccupation (j:Fin n) (S:Finset (Fin (2*n))):ℝ:=
  (if evenCoord j∈S then 1 else 0)+(if oddCoord j∈S then 1 else 0)

noncomputable def affineOccupation (b:Fin n→ℝ) (x:PlaneFock n):ℝ :=
  ∑ S:Finset (Fin (2*n)), (∑ j:Fin n,b j^2*planeOccupation j S)*‖x S‖^2

theorem planeOccupation_bounds (j:Fin n) (S:Finset (Fin (2*n))) :
    0≤planeOccupation j S ∧ planeOccupation j S≤2 := by
  unfold planeOccupation
  split_ifs <;> norm_num

theorem affineOccupation_nonneg (b:Fin n→ℝ) (x:PlaneFock n) :
    0≤affineOccupation b x := by
  unfold affineOccupation
  apply Finset.sum_nonneg; intro S _
  exact mul_nonneg (Finset.sum_nonneg fun j _=>mul_nonneg (sq_nonneg _) (planeOccupation_bounds j S).1) (sq_nonneg _)

theorem affine_diag_expect (D:FockOp n) (a:Finset (Fin (2*n))→ℝ) (x:PlaneFock n)
    (h:∀ S,D x S=(a S:ℂ)*x S) :
    (wickExpectation x D).re=∑ S,a S*‖x S‖^2 := by
  change (Inner.inner ℂ x (D x)).re=_
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [h]
  change ((a S:ℂ)*x S*star (x S)).re=_
  rw [show (a S:ℂ)*x S*star (x S)=(a S:ℂ)*(x S*star (x S)) by ring,
    Complex.star_def,Complex.mul_conj',Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem affine_weighted_comm_expect (b:Fin n→ℝ) (hb:∑ i,b i^2=1) (x:PlaneFock n) :
    ‖star (weightedLower b) x‖^2-‖weightedLower b x‖^2=‖x‖^2-affineOccupation b x := by
  let A:=weightedLower b
  have hd:∀ S,(A*star A-star A*A) x S=((1-∑ j,b j^2*planeOccupation j S:ℝ):ℂ)*x S:=by
    intro S
    rw [weighted_commutator_apply]
    congr 1
    unfold weightedDiagonal planeDiagonal planeOccupation
    push_cast
    simp_rw [mul_sub,Finset.sum_sub_distrib, mul_one]
    rw [show ∑ j:Fin n,(b j:ℂ)^2=1 by exact_mod_cast hb]
    have hs:∑ j:Fin n,(b j:ℂ)^2*((↑(if evenCoord j∈S then (1:ℝ) else 0):ℂ)+(↑(if oddCoord j∈S then (1:ℝ) else 0):ℂ))=
       (∑ j:Fin n,(b j:ℂ)^2*(if evenCoord j∈S then 1 else 0))+(∑ j:Fin n,(b j:ℂ)^2*(if oddCoord j∈S then 1 else 0)):=by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases he:evenCoord j∈S <;> by_cases ho:oddCoord j∈S <;> simp [he,ho] <;> ring
    rw [hs]
    ring
  have h:=affine_diag_expect _ _ x hd
  rw [map_sub,Complex.sub_re,wickExpectation_self_star,wickExpectation_star_self] at h
  rw [EuclideanSpace.norm_sq_eq x,affineOccupation]
  simpa only [sub_mul,one_mul,Finset.sum_sub_distrib] using h

theorem affine_plane_cre_ann (j:Fin n) (x:PlaneFock n) :
    ‖star (lowerPlane j) x‖^2-‖lowerPlane j x‖^2 =
      ∑ S:Finset (Fin (2*n)),(1-planeOccupation j S)*‖x S‖^2 := by
  have h:=affine_diag_expect (lowerPlane j*star (lowerPlane j)-star (lowerPlane j)*lowerPlane j)
      (fun S=>1-planeOccupation j S) x (fun S=>by
        rw [pair_diagonal_apply]
        congr 1
        unfold planeOccupation
        by_cases he:evenCoord j∈S <;> by_cases ho:oddCoord j∈S <;> simp [he,ho] <;> ring)
  rw [map_sub,Complex.sub_re,wickExpectation_self_star,wickExpectation_star_self] at h
  exact h

theorem affine_lower_mass (b:Fin n→ℝ) (x:PlaneFock n) :
    ∑ j:Fin n,b j^2*‖lowerPlane j x‖^2≤affineOccupation b x/2 := by
  unfold affineOccupation
  have h (j:Fin n):‖lowerPlane j x‖^2=∑ S:Finset (Fin (2*n)), if evenCoord j∈S∧oddCoord j∈S then ‖x S‖^2 else 0:=physicalPair_mass j x
  simp_rw [h,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_le_sum; intro S _
  rw [Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_le_sum; intro j _
  unfold planeOccupation
  by_cases he:evenCoord j∈S <;> by_cases ho:oddCoord j∈S <;> simp [he,ho] <;> nlinarith [sq_nonneg (b j),sq_nonneg ‖x S‖,mul_nonneg (sq_nonneg (b j)) (sq_nonneg ‖x S‖)]

theorem affine_upper_mass (b:Fin n→ℝ) (hb:∑ i,b i^2=1) (x:PlaneFock n) :
    ∑ j:Fin n,b j^2*‖star (lowerPlane j) x‖^2≤‖x‖^2-affineOccupation b x/2 := by
  have h:=affine_lower_mass b x
  have he:∑ j:Fin n,b j^2*‖star (lowerPlane j) x‖^2-
      ∑ j:Fin n,b j^2*‖lowerPlane j x‖^2=‖x‖^2-affineOccupation b x:=by
    rw [←Finset.sum_sub_distrib]
    simp_rw [←mul_sub,affine_plane_cre_ann,Finset.mul_sum]
    rw [Finset.sum_comm,EuclideanSpace.norm_sq_eq,affineOccupation,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro S _
    calc
      _ = ∑ j:Fin n,(b j^2*(1-planeOccupation j S))*‖x S‖^2:=by
        apply Finset.sum_congr rfl; intro j _; ring
      _ = (∑ j:Fin n,b j^2*(1-planeOccupation j S))*‖x S‖^2:=by rw [Finset.sum_mul]
      _ = _:=by simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,hb]; ring
  linarith only [he,h]
end
end YangEvenCuts
