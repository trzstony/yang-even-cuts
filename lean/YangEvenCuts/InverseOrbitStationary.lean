import YangEvenCuts.InverseOrbit
import YangEvenCuts.InversePairDerivative
namespace YangEvenCuts
open scoped InnerProductSpace
set_option maxHeartbeats 400000
variable {n:ℕ}

theorem inverseOrbit_toggle_stationarity (f x:PlaneFock n) (z:ℝ) (hz:0<z) (hx:x∈inverseOrbit f)
    (hmax:‖inverseDamp z x‖^2=inverseP f z) (i:Fin (2*n)):
    ‖Reused.ann i (inverseDamp z x)‖^2≤‖inverseDamp z x‖^2/2:=
  (inverseToggle_stationary i z hz x (inverseP_max_stationary f x z hx hmax _ (InverseOrbitGenerator.toggle i))).2

theorem inverseOrbit_pair_stationarity (f x:PlaneFock n) (z:ℝ) (hz:0<z) (hx:x∈inverseOrbit f)
    (hmax:‖inverseDamp z x‖^2=inverseP f z) (i j:Fin (2*n)) (hij:i≠j):
    ⟪inverseDamp z x,inversePairCreator i j (inverseDamp z x)⟫_ℂ=0:=by
  apply inversePair_stationary z hz i j x
  · intro θ
    exact inverseP_max_stationary f x z hx hmax _ (InverseOrbitGenerator.plane i j hij 1 (by simp) θ)
  · intro θ
    exact inverseP_max_stationary f x z hx hmax _ (InverseOrbitGenerator.plane i j hij Complex.I (by simp) θ)

theorem inverseOrbit_pair_block_stationarity (f x:PlaneFock n) (z:ℝ) (hz:0<z) (hx:x∈inverseOrbit f)
    (hmax:‖inverseDamp z x‖^2=inverseP f z) (I:Finset (Fin (2*n))) (hI:I.card=2):
    ⟪physicalOrderedAnn I.sort (inverseDamp z x),inverseDamp z x⟫_ℂ=0:=by
  obtain ⟨i,j,hij,hIJ⟩:=Finset.card_eq_two.mp hI
  subst I
  by_cases h:i<j
  · have hsort:({i,j}:Finset (Fin (2*n))).sort=[i,j]:=by
      rw [Finset.sort_insert (r:=fun a b:Fin (2*n)=>a≤b) (s:=({j}:Finset (Fin (2*n)))) (a:=i) (fun b hb=>by have :b=j:=Finset.mem_singleton.mp hb; subst b; exact h.le) (by simp [hij])]
      simp
    rw [hsort]
    simp only [physicalOrderedAnn,one_mul]
    rw [←LinearMap.adjoint_inner_right,←LinearMap.star_eq_adjoint,star_mul,Reused.star_ann,Reused.star_ann]
    exact inverseOrbit_pair_stationarity f x z hz hx hmax i j hij
  · have h' : j < i :=lt_of_le_of_ne (le_of_not_gt h) hij.symm
    rw [show ({i,j}:Finset (Fin (2*n)))={j,i} by ext k; simp [or_comm]]
    have hsort:({j,i}:Finset (Fin (2*n))).sort=[j,i]:=by
      rw [Finset.sort_insert (r:=fun a b:Fin (2*n)=>a≤b) (s:=({i}:Finset (Fin (2*n)))) (a:=j) (fun b hb=>by have :b=i:=Finset.mem_singleton.mp hb; subst b; exact h'.le) (by simp [hij.symm])]
      simp
    rw [hsort]
    simp only [physicalOrderedAnn,one_mul]
    rw [←LinearMap.adjoint_inner_right,←LinearMap.star_eq_adjoint,star_mul,Reused.star_ann,Reused.star_ann]
    exact inverseOrbit_pair_stationarity f x z hz hx hmax j i hij.symm

end YangEvenCuts
