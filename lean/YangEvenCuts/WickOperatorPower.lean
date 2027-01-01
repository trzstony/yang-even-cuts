import YangEvenCuts.WickGaussianVectorMoment
import YangEvenCuts.WickSampleAmplitude
import YangEvenCuts.WickContinuationPhysical

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι]
variable {R:Type*} [Semiring R]

def wickOrderedProduct (A:ι→R) {s:ℕ} (f:Fin s→ι) : R :=
  (List.ofFn (fun k=>A (f k))).prod

theorem wickOrderedProduct_cons (A:ι→R) {s:ℕ} (f:Fin s→ι) (i:ι) :
    wickOrderedProduct A (Fin.cons i f)=A i*wickOrderedProduct A f:=by
  simp [wickOrderedProduct,List.ofFn_succ]

theorem wickOperatorPower_expand (A:ι→R) (s:ℕ) :
    (∑ i,A i)^s=∑ f:Fin s→ι,wickOrderedProduct A f := by
  classical
  induction s with
  | zero => simp [wickOrderedProduct]
  | succ s ih =>
    rw [pow_succ',ih,Finset.sum_mul]
    simp_rw [Finset.mul_sum,←wickOrderedProduct_cons]
    calc
      _ = ∑ p:ι×(Fin s→ι),wickOrderedProduct A (Fin.cons p.1 p.2):=(Fintype.sum_prod_type _).symm
      _ = _:=Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s+1)=>ι)) _ _ (fun p=>rfl)

end
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {d:ℕ}
variable {s:ℕ}

theorem wickOrderedProduct_smul (A:ι→WickOp d) (z:ι→ℂ) (f:Fin s→ι) :
    wickOrderedProduct (fun i=>z i • A i) f=(∏ k:Fin s,z (f k)) • wickOrderedProduct A f := by
  induction s with
  | zero => simp [wickOrderedProduct]
  | succ s ih =>
    let u:=fun k:Fin s=>f k.succ
    have hf:f=Fin.cons (f 0) u:=by funext k; refine Fin.cases ?_ (fun j=>?_) k <;> simp [u]
    rw [hf,wickOrderedProduct_cons,wickOrderedProduct_cons,ih,Fin.prod_univ_succ]
    simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

noncomputable def wickSampleWord (A:ι→WickOp d) (ξ:Reused.Fk (Fin d)) (f:Fin s→ι) :
    Reused.Fk (Fin d) := wickOrderedProduct A f ξ

set_option maxHeartbeats 800000 in
theorem wickOperatorPower_polynomial (g:ι→ℝ) (A:ι→WickOp d) (ξ:Reused.Fk (Fin d))
    (x:ι→ℝ×ℝ) :
    ((∑ i:ι,((Real.sqrt (g i):ℂ)*wickPolarPoint (x i)) • A i)^s) ξ =
      wickGaussianPolynomial g (wickSampleWord A ξ (s:=s)) x := by
  rw [wickOperatorPower_expand,LinearMap.sum_apply]
  unfold wickGaussianPolynomial
  apply Finset.sum_congr rfl
  intro f _
  rw [wickOrderedProduct_smul,LinearMap.smul_apply]
  unfold wickRootWeight
  rw [Finset.prod_mul_distrib,Complex.ofReal_prod,wickSample_product_multiplicity (fun i=>wickPolarPoint (x i)) f]
  rfl

end
end YangEvenCuts
