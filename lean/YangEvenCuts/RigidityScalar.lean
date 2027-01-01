import YangEvenCuts.StringExtendRate
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 750000

theorem rigidity_yang_cocycle (i j k l:ℕ):
    yang i j (k+l)*yang (i+j) k l=yang j k (i+l)*yang i (j+k) l:=by
  unfold yang
  rw [show j+(k+l)=j+k+l by omega,show k+l+i=l+i+k by omega,
    show i+j+(k+l)=i+j+k+l by omega,show (i+j)+k+l=i+j+k+l by rfl,
    show l+(i+j)=l+i+j by omega,show j+k+(i+l)=i+j+k+l by omega,
    show k+(i+l)=l+i+k by omega,show (i+l)+j=l+i+j by omega,
    show i+(j+k)=i+j+k by omega,show (j+k)+l=j+k+l by rfl,show l+i=i+l by omega]
  field_simp
  <;> ring

theorem rigidity_D_cocycle (i j k l:ℕ):
    Real.sqrt (yang i j (k+l))*Real.sqrt (yang (i+j) k l)=
      Real.sqrt (yang j k (i+l))*Real.sqrt (yang i (j+k) l):=by
  rw [←Real.sqrt_mul (yang_pos _ _ _).le,←Real.sqrt_mul (yang_pos _ _ _).le,rigidity_yang_cocycle]

theorem rigidity_higher_singles (m:ℕ) (ξ:ℝ) (hξ:0≤ξ) (hξ1:ξ≤1/4):
    ∑ j∈Finset.range m,((2*((j:ℝ)+2)+1)*ξ^(j+1))≤10*ξ:=by
  let a:=fun j:ℕ=>(2*((j:ℝ)+2)+1)*ξ^(j+1)
  have ha (j:ℕ):0≤a j:=by unfold a; positivity
  have hstep (j:ℕ):a (j+1)≤a j/2:=by
    unfold a
    rw [show j+1+1=(j+1)+1 by rfl,pow_succ]
    push_cast
    have H: (2*((j:ℝ)+1+2)+1)*ξ≤(2*((j:ℝ)+2)+1)/2:=by
      have HH:=mul_le_mul_of_nonneg_left hξ1 (show 0≤2*((j:ℝ)+1+2)+1 by positivity)
      nlinarith only [HH,Nat.cast_nonneg (α:=ℝ) j]
    have HH:=mul_le_mul_of_nonneg_right H (pow_nonneg hξ (j+1))
    nlinarith only [HH]
  have hrecur:∀ j:ℕ,a j≤5*ξ*(1/2:ℝ)^j:=by
    intro j
    induction j with
    | zero=>simp [a] <;> ring_nf <;> rfl
    | succ j ih=>
      have H:=div_le_div_of_nonneg_right ih (by norm_num:0≤(2:ℝ))
      exact (hstep j).trans (H.trans_eq (by rw [pow_succ]; ring))
  have Hgeom:∑ j∈Finset.range m,(1/2:ℝ)^j≤2:=by
    have H:(∑ j∈Finset.range m,(1/2:ℝ)^j)*(1-(1/2:ℝ))=1-(1/2:ℝ)^m:=geom_sum_mul_of_le_one (by norm_num) m
    nlinarith [pow_nonneg (by norm_num:(0:ℝ)≤1/2) m]
  calc
    _≤∑ j∈Finset.range m,5*ξ*(1/2:ℝ)^j:=Finset.sum_le_sum (fun j _=>hrecur j)
    _=5*ξ*(∑ j∈Finset.range m,(1/2:ℝ)^j):=by rw [Finset.mul_sum]
    _≤_:=by nlinarith [mul_le_mul_of_nonneg_left Hgeom (show 0≤5*ξ by positivity)]

end YangEvenCuts
