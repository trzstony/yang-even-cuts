import YangEvenCuts.PairAffineCreation
import YangEvenCuts.SubsetPowerScale
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 800000

noncomputable def stringKappaProduct (n p:ℕ):ℕ→ℝ
  | 0=>1
  | k+1=>stringKappaProduct n p k*pairKappa n (p+k+1)

theorem stringKappa_pos (n p:ℕ) (hp:p<n):0<pairKappa n (p+1):=by
  unfold pairKappa
  have H:(p:ℝ)<n:=by exact_mod_cast hp
  push_cast
  exact div_pos (mul_pos (by positivity) (by linarith)) (by exact_mod_cast (show 0<n by omega))

theorem stringKappaProduct_pos (n p k:ℕ) (h:p+k≤n):0<stringKappaProduct n p k:=by
  induction k with
  | zero=>simp [stringKappaProduct]
  | succ k ih=>
    rw [stringKappaProduct]
    exact mul_pos (ih (by omega)) (stringKappa_pos n (p+k) (by omega))

theorem stringKappaProduct_factorial (n p k:ℕ) (hn:0<n) (h:p+k≤n):
    stringKappaProduct n p k=(((p+k).factorial:ℝ)*((n-p).factorial:ℝ))/
      ((p.factorial:ℝ)*((n-p-k).factorial:ℝ)*(n:ℝ)^k):=by
  induction k with
  | zero=>simp [stringKappaProduct]; field_simp
  | succ k ih=>
    rw [stringKappaProduct,ih (by omega),pairKappa,show p+(k+1)=p+k+1 by omega,
        show n-p-k=(n-p-(k+1))+1 by omega]
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    have H:((n-p-(k+1):ℕ):ℝ)+1=(n:ℝ)-p-k:=by
      push_cast [Nat.cast_sub (show p≤n by omega),Nat.cast_sub (show k+1≤n-p by omega)]
      ring
    rw [H]
    have hN:(n:ℝ)≠0:=by positivity
    have hsub:(n:ℝ)-p-k≠0:=by
      have H:((p+k+1:ℕ):ℝ)≤n:=by exact_mod_cast h
      push_cast at H
      linarith
    field_simp [hN,hsub]
    <;> ring

theorem stringFlat_pos (n j:ℕ) (hn:0<n) (hj:j≤n):0<subsetFlat n j:=by
  unfold subsetFlat
  positivity [show 0<(n.choose j:ℝ) by exact_mod_cast Nat.choose_pos hj]

theorem stringKappaProduct_flat (n p k:ℕ) (hn:0<n) (h:p+k≤n):
    stringKappaProduct n p k=((p+k).factorial:ℝ)^2*subsetFlat n (p+k)/
      ((p.factorial:ℝ)^2*subsetFlat n p):=by
  induction k with
  | zero=>simp [stringKappaProduct]; field_simp [ne_of_gt (stringFlat_pos n p hn (by omega))]
  | succ k ih=>
    rw [stringKappaProduct,ih (by omega),pairKappa]
    have H:=subsetFlat_neighbor n (p+k) (by omega)
    have HE:subsetFlat n (p+k+1)=((n:ℝ)-(p+k:ℕ))/((n:ℝ)*((p+k:ℕ)+1))*subsetFlat n (p+k):=
      (div_eq_iff (stringFlat_pos n (p+k) hn (by omega)).ne').mp H
    rw [show p+(k+1)=p+k+1 by omega,HE,Nat.factorial_succ]
    push_cast
    have hN:(n:ℝ)≠0:=by positivity
    have hP:((p:ℝ)+k+1)≠0:=by positivity
    field_simp [hN,hP,ne_of_gt (stringFlat_pos n p hn (by omega))]
    <;> ring

theorem stringFlat_yang (n p k:ℕ) (hn:0<n) (h:p+k≤n):
    stringKappaProduct n p k=yang k p (n-p-k)*((k.factorial:ℝ)^2*subsetFlat n k):=by
  rw [stringKappaProduct_factorial n p k hn h]
  unfold subsetFlat yang
  rw [show p+(n-p-k)=n-k by omega,show n-p-k+k=n-p by omega,show k+p+(n-p-k)=n by omega,
    show k+p=p+k by omega]
  have H:=congrArg (fun z:ℕ=>(z:ℝ)) (Nat.choose_mul_factorial_mul_factorial (show k≤n by omega))
  push_cast at H
  rw [div_pow,one_pow]
  have hN:(n:ℝ)≠0:=by positivity
  field_simp [hN] at *
  linear_combination -H

end YangEvenCuts
