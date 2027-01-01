import YangEvenCuts.PairSpectralBands
import YangEvenCuts.SpectralBlockIterate

/-! Explicit finite-dimensional band projection, and compressed
Gram operator on its true invariant Hilbert subspace. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def bandProj (A : EndOp E) (j : ℝ) : EndOp E := by
  classical
  let B := gramBasis A
  refine {
    toFun := fun x => B.repr.symm (WithLp.toLp 2 fun i =>
      if j^2 ≤ gramEigenvalues A i+1 ∧ gramEigenvalues A i+1 < (j+1)^2 then B.repr x i else 0)
    map_add' := ?_
    map_smul' := ?_
  }
  · intro x y
    rw [← map_add]
    congr 1
    ext i
    simp only [WithLp.ofLp_toLp,PiLp.add_apply,map_add]
    split_ifs <;> simp
  · intro c x
    rw [← map_smul]
    congr 1
    ext i
    simp only [WithLp.ofLp_toLp,PiLp.smul_apply,map_smul,RingHom.id_apply]
    split_ifs <;> simp

theorem bandProj_repr (A : EndOp E) (j:ℝ) (x:E) (i:Fin (Module.finrank ℂ E)) :
    (gramBasis A).repr (bandProj A j x) i =
    if j^2≤gramEigenvalues A i+1 ∧ gramEigenvalues A i+1<(j+1)^2
    then (gramBasis A).repr x i else 0 := by
  classical
  unfold bandProj
  simp

theorem bandProj_mem (A : EndOp E) (j:ℝ) (x:E) : bandProj A j x∈gramBand A j := by
  intro i hi
  rw [bandProj_repr,if_neg hi]

theorem bandProj_fix (A : EndOp E) (j:ℝ) (x:E) (hx:x∈gramBand A j) : bandProj A j x=x := by
  apply (gramBasis A).repr.injective
  ext i
  rw [bandProj_repr]
  split_ifs with hi
  · rfl
  · exact (hx i hi).symm

theorem bandProj_contract (A : EndOp E) (j:ℝ) (x:E) : ‖bandProj A j x‖≤‖x‖ := by
  have h : ‖bandProj A j x‖^2≤‖x‖^2 := by
    rw [← (gramBasis A).repr.norm_map (bandProj A j x),← (gramBasis A).repr.norm_map x,
      EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    rw [bandProj_repr]
    split_ifs <;> simp
  exact le_of_sq_le_sq h (norm_nonneg _)

theorem bandProj_commute (A : EndOp E) (j:ℝ) (x:E) :
    bandProj A j ((alN A+1) x)=(alN A+1) (bandProj A j x) := by
  apply (gramBasis A).repr.injective
  ext i
  rw [bandProj_repr,gramBasis_diag,gramBasis_diag,bandProj_repr]
  split_ifs <;> simp

theorem gramBand_quadratic (A : EndOp E) (j:ℝ) (x:E) (hx:x∈gramBand A j) :
    j^2*‖x‖^2 ≤ (Inner.inner ℂ x ((alN A+1) x)).re ∧
    (Inner.inner ℂ x ((alN A+1) x)).re ≤ (j+1)^2*‖x‖^2 := by
  let B := gramBasis A
  have he : (Inner.inner ℂ x ((alN A+1) x)).re =
      ∑ i, (gramEigenvalues A i+1)*‖B.repr x i‖^2 := by
    rw [← B.repr.inner_map_map,PiLp.inner_apply,Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [gramBasis_diag]
    simp only [RCLike.inner_apply,starRingEnd_apply]
    rw [show ((gramEigenvalues A i+1 : ℝ):ℂ)*B.repr x i*star (B.repr x i) =
      ((gramEigenvalues A i+1 : ℝ):ℂ)*(B.repr x i*star (B.repr x i)) by ring]
    simp [Complex.star_def,Complex.mul_conj',pow_two,Complex.mul_re]
  rw [he,← B.repr.norm_map x,EuclideanSpace.norm_sq_eq,Finset.mul_sum,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro i _
  · by_cases hi : j^2≤gramEigenvalues A i+1 ∧ gramEigenvalues A i+1<(j+1)^2
    · exact mul_le_mul_of_nonneg_right hi.1 (sq_nonneg _)
    · rw [hx i hi,norm_zero]; simp
  · by_cases hi : j^2≤gramEigenvalues A i+1 ∧ gramEigenvalues A i+1<(j+1)^2
    · exact mul_le_mul_of_nonneg_right hi.2.le (sq_nonneg _)
    · rw [hx i hi,norm_zero]; simp

noncomputable def bandN (A : EndOp E) (j:ℝ) : EndOp (gramBand A j) :=
  ((alN A+1).comp (gramBand A j).subtype).codRestrict (gramBand A j)
    (fun x => gramBand_invariant A j x x.property)

set_option maxRecDepth 2048 in
noncomputable def bandBlock (A : EndOp E) (k j:ℝ) (X:EndOp E) :
    gramBand A j →ₗ[ℂ] gramBand A k :=
  let L : gramBand A j →ₗ[ℂ] E := (bandProj A k).comp (X.comp (gramBand A j).subtype)
  L.codRestrict (gramBand A k) (fun x => by
    change bandProj A k (X (x:E)) ∈ gramBand A k
    exact bandProj_mem A k _)

theorem bandN_apply (A : EndOp E) (j:ℝ) (x:gramBand A j) :
    ((bandN A j x : gramBand A j):E)=(alN A+1) x := rfl

theorem bandBlock_apply (A : EndOp E) (k j:ℝ) (X:EndOp E) (x:gramBand A j) :
    ((bandBlock A k j X x : gramBand A k):E)=bandProj A k (X x) := rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem bandBlock_comm (A : EndOp E) (k j:ℝ) (X:EndOp E) :
    sylvester (bandN A k) (bandN A j) (bandBlock A k j X) =
      bandBlock A k j (opComm (alN A) X) := by
  ext x
  simp only [sylvester,LinearMap.sub_apply,LinearMap.comp_apply,Submodule.coe_sub,bandN_apply,bandBlock_apply]
  rw [← bandProj_commute,← map_sub]
  congr 1
  simp [opComm,LinearMap.add_apply,LinearMap.sub_apply,mul_apply_eq_comp,one_apply_eq_self]

theorem bandBlock_iter (A : EndOp E) (k j:ℝ) (X:EndOp E) (h:ℕ) :
    ((sylvester (bandN A k) (bandN A j))^[h] (bandBlock A k j X)) =
    bandBlock A k j ((opComm (alN A))^[h] X) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply',ih,bandBlock_comm,Function.iterate_succ_apply']

#print axioms gramBand_quadratic
#print axioms bandBlock_iter
end
end YangEvenCuts
