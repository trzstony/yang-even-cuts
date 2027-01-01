import YangEvenCuts.InverseLocalEntry
import YangEvenCuts.InversePairedCompact
import YangEvenCuts.InverseLocalSpectrum
namespace YangEvenCuts
open scoped BigOperators Matrix
set_option maxHeartbeats 600000
variable {n:ℕ}

def inverseLocalSet (i:Fin 4):Finset Bool:=
  ![∅,Finset.univ,{false},{true}] i

theorem inverseLocalSet_bijective:Function.Bijective inverseLocalSet:=by decide

noncomputable def inverseLocalSetEquiv:Fin 4≃Finset Bool:=
  Equiv.ofBijective inverseLocalSet inverseLocalSet_bijective

noncomputable def inverseLocalMatrix (A B p:ℝ):Matrix (Fin 4) (Fin 4) ℂ:=
  fun i j=>inverseLocalEntry A B p (inverseLocalSet i) (inverseLocalSet j)

theorem inverseLocalMatrix_eq (A B p:ℝ):
    inverseLocalMatrix A B p=
      !![(Real.sqrt (1-p):ℂ),0,0,0;
         (A:ℂ)^2*(Real.sqrt p:ℂ),(B:ℂ)^2*(Real.sqrt (1-p):ℂ),0,0;
         0,0,(B:ℂ)*(Real.sqrt (1-p):ℂ),0;
         0,0,0,(B:ℂ)*(Real.sqrt (1-p):ℂ)]:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inverseLocalMatrix,inverseLocalEntry,inverseLocalSet,show (Finset.univ:Finset Bool)={false,true} by decide,show (∅:Finset Bool)≠{false,true} by decide,show ({false,true}:Finset Bool)≠{false} by decide,show ({false}:Finset Bool)≠{false,true} by decide,show ({true}:Finset Bool)≠{false,true} by decide] <;> ring

theorem inverseLocalMatrix_gram (A B p:ℝ) (hA:0≤A) (hB:0≤B) (hp:0≤p) (hp1:p≤1):
    (inverseLocalMatrix A B p).conjTranspose*inverseLocalMatrix A B p=
      !![((1-p+A^4*p:ℝ):ℂ),((A^2*B^2*Real.sqrt (p*(1-p)):ℝ):ℂ),0,0;
         ((A^2*B^2*Real.sqrt (p*(1-p)):ℝ):ℂ),((B^4*(1-p):ℝ):ℂ),0,0;
         0,0,((B^2*(1-p):ℝ):ℂ),0;
         0,0,0,((B^2*(1-p):ℝ):ℂ)]:=by
  have h1:=Real.sq_sqrt hp
  have h2:=Real.sq_sqrt (sub_nonneg.mpr hp1)
  have h1c:(Real.sqrt p:ℂ)^2=(p:ℂ):=by exact_mod_cast h1
  have h2c:(Real.sqrt (1-p):ℂ)^2=(1:ℂ)-(p:ℂ):=by exact_mod_cast h2
  rw [inverseLocalMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,Complex.conj_ofReal] <;>
    try rw [Real.sqrt_mul hp] <;>
    push_cast <;>
    try ring
  all_goals first | linear_combination h2c+(A:ℂ)^4*h1c | linear_combination (B:ℂ)^4*h2c | linear_combination (B:ℂ)^2*h2c

theorem inverseLocalTensor_coeff (A B:ℝ) (p:Fin n→ℝ) (x:PlaneFock n) (S:Finset (Fin (2*n))):
    wedgeFock (fockD (fun _=>A) (inversePairedProduct p)) (fockD (fun _=>B) x) S=
      ∑ T:Finset (Fin (2*n)),(∏ i:Fin n,inverseLocalEntry A B (p i) (inverseOcc S i) (inverseOcc T i))*x T:=by
  conv_lhs=>rw [fockDelta_expansion x]
  simp only [map_sum,map_smul,wedgeFock_sum_right,wedgeFock_smul_right,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,inverseLocalEntry_prod]
  apply Finset.sum_congr rfl
  intro T hT
  ring

end YangEvenCuts
