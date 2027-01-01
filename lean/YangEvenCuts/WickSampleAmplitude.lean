import YangEvenCuts.WickSymmetricMoment

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem wickSample_product_multiplicity {R:Type*} [CommMonoid R] (z:ι→R) {s:ℕ} (f:Fin s→ι) :
    (∏ k:Fin s,z (f k))=∏ i:ι,z i^(wickMultiplicity f i) := by
  classical
  induction s with
  | zero => simp [wickMultiplicity]
  | succ s ih =>
    let u:=fun k:Fin s=>f k.succ
    have hf:f=Fin.cons (f 0) u:=by funext k; refine Fin.cases ?_ (fun j=>?_) k <;> simp [u]
    rw [Fin.prod_univ_succ]
    change z (f 0)*(∏ k:Fin s,z (u k))=_
    rw [ih u]
    conv_rhs=>rw [hf]
    simp_rw [wickMultiplicity_cons,pow_add,Finset.prod_mul_distrib]
    -- The extra exponent is one only at the newly prepended coordinate.
    have he:(∏ i:ι,z i^(if i=f 0 then 1 else 0))=z (f 0):=by
      rw [Finset.prod_eq_single (f 0)]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    rw [he]
    exact mul_comm _ _

noncomputable def wickRootWeight (g:ι→ℝ) {s:ℕ} (f:Fin s→ι) : ℝ :=
  ∏ k:Fin s,Real.sqrt (g (f k))

theorem wickRootWeight_nonneg (g:ι→ℝ) {s:ℕ} (f:Fin s→ι) : 0≤wickRootWeight g f :=
  Finset.prod_nonneg (fun k _=>Real.sqrt_nonneg _)

theorem wickRootWeight_perm (g:ι→ℝ) {s:ℕ} (f:Fin s→ι) (e:Equiv.Perm (Fin s)) :
    wickRootWeight g (f∘e)=wickRootWeight g f:=wickSample_weight_perm (fun i=>Real.sqrt (g i)) f e

theorem wickRootWeight_sq (g:ι→ℝ) (hg:∀ i,0≤g i) {s:ℕ} (f:Fin s→ι) :
    wickRootWeight g f^2=wickSampleWeight g f := by
  unfold wickRootWeight wickSampleWeight
  rw [←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro k _
  exact Real.sq_sqrt (hg _)

end
end YangEvenCuts
