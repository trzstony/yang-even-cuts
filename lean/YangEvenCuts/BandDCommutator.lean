import YangEvenCuts.GramSquareRoot
import YangEvenCuts.BandOffDiagonalBoth

/-! The exact compressed Sylvester sum identity for [D,T], with the
positive spectral band lower bounds needed even for adjacent bands. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem gramD_invariant (A : EndOp E) (j:ℝ) (x:E) (hx:x∈gramBand A j) :
    gramD A x∈gramBand A j := by
  intro i hi
  rw [gramD,spectralDiag_repr,hx i hi,mul_zero]

set_option maxRecDepth 2048 in
noncomputable def bandD (A : EndOp E) (j:ℝ) : EndOp (gramBand A j) :=
  ((gramD A).comp (gramBand A j).subtype).codRestrict (gramBand A j)
    (fun x => by change gramD A (x:E) ∈ gramBand A j; exact gramD_invariant A j x x.property)

theorem bandD_apply (A : EndOp E) (j:ℝ) (x:gramBand A j) :
    ((bandD A j x : gramBand A j):E)=gramD A x := rfl

theorem gramD_comm_sum (A X : EndOp E) :
    gramD A * opComm (gramD A) X + opComm (gramD A) X * gramD A =
      opComm (alN A) X := by
  calc
    _ = opComm (gramD A * gramD A) X := by unfold opComm; noncomm_ring
    _ = _ := by rw [gramD_sq]; unfold opComm; noncomm_ring

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem bandD_comm_sum (A X:EndOp E) (k j:ℝ) (x:gramBand A j) :
    bandD A k (bandBlock A k j (opComm (gramD A) X) x) +
      bandBlock A k j (opComm (gramD A) X) (bandD A j x) =
    bandBlock A k j (opComm (alN A) X) x := by
  apply Subtype.ext
  simp only [Submodule.coe_add,bandD_apply,bandBlock_apply]
  have hcomm (y:E) : gramD A (bandProj A k y)=bandProj A k (gramD A y) :=
    (spectralDiag_commutes_proj A Real.sqrt k y).symm
  rw [hcomm,← map_add]
  congr 1
  have he := congrArg (fun Y:EndOp E => Y (x:E)) (gramD_comm_sum A X)
  simpa only [LinearMap.add_apply,mul_apply_eq_comp] using he

theorem bandD_comm_bound_of_residual (A X:EndOp E) (k j:ℝ) (hk:1≤k) (hj:1≤j)
    (M:ℝ) (hM:0≤M) (hres : ∀ x:gramBand A j, ‖bandBlock A k j (opComm (alN A) X) x‖≤M*‖x‖)
    (x:gramBand A j) :
    ‖bandBlock A k j (opComm (gramD A) X) x‖≤M/(k+j)*‖x‖ := by
  classical
  by_cases hs:Subsingleton (gramBand A j)
  · letI := hs
    rw [Subsingleton.elim x 0,LinearMap.map_zero]; simp
  · letI : Nontrivial (gramBand A j) := not_subsingleton_iff_nontrivial.mp hs
    have hl (y:gramBand A k) : k*‖y‖^2≤(Inner.inner ℂ y (bandD A k y)).re :=
      (gramD_band_quadratic A k hk y y.property).1
    have hr (y:gramBand A j) : j*‖y‖^2≤(Inner.inner ℂ y (bandD A j y)).re :=
      (gramD_band_quadratic A j hj y y.property).1
    exact sum_sylvester_bound (bandD A k) (bandD A j) (bandBlock A k j (opComm (gramD A) X))
      k j M (by linarith) hM hl hr (fun y => by rw [bandD_comm_sum]; exact hres y) x

#print axioms bandD_comm_bound_of_residual
end
end YangEvenCuts
