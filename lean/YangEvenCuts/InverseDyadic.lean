import YangEvenCuts.InversePBounds
import Mathlib.Algebra.Order.Floor.Ring
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverse_degree_mean_nonneg (f:PlaneFock n):0 ≤ inverseDegreeMean f:=by
  unfold inverseDegreeMean
  positivity

theorem inverse_dyadic_choice (f:PlaneFock n) (hn:‖f‖=1) (B:ℝ) (hB:0<B)
    (hΔ:0<1-inverseP f B):
    let Δ:=1-inverseP f B
    let M:=inverseDegreeMean f
    let L:=1+Real.log (2+B*M/Δ)
    ∃ z:ℝ,0<z ∧ z ≤ B ∧ Δ/(8*M) ≤ z ∧ 1/2 ≤ inverseP f z ∧
      Δ/(16*L) ≤ inverseP f z-inverseP f (2*z):=by
  dsimp only
  let Δ:=1-inverseP f B
  let M:=inverseDegreeMean f
  let δ:=min Δ (1/2)
  let L:=1+Real.log (2+B*M/Δ)
  change ∃ z:ℝ,0<z ∧ z ≤ B ∧ Δ/(8*M) ≤ z ∧ 1/2 ≤ inverseP f z ∧ Δ/(16*L) ≤ inverseP f z-inverseP f (2*z)
  have hΔ0:0<Δ:=hΔ
  have hP:=inverseP_bounds f hn B hB.le
  have hΔ1:Δ ≤ 1:=by dsimp [Δ]; linarith [hP.1]
  have hΔM:Δ ≤ B*M:=hP.2.2
  have hM:0<M:=by by_contra! h; linarith [mul_nonpos_of_nonneg_of_nonpos hB.le h]
  have hδ:0<δ:=lt_min hΔ0 (by norm_num)
  have hδΔ:δ ≤ Δ:=min_le_left _ _
  have hδhalf:δ ≤ 1/2:=min_le_right _ _
  have hδlo:Δ/2 ≤ δ:=le_min (by linarith) (by linarith)
  let a:=δ/(4*M)
  have ha:0<a:=by positivity
  have haB:a<B:=by
    dsimp [a]
    apply (div_lt_iff₀ (by positivity : 0<4*M)).2
    nlinarith only [hδΔ,hΔM,hΔ0]
  have haD:Δ/(8*M) ≤ a:=by
    dsimp [a]
    apply (div_le_div_iff₀ (by positivity : 0<8*M) (by positivity : 0<4*M)).2
    nlinarith only [mul_le_mul_of_nonneg_right hδlo hM.le]
  have hloga:0 ≤ Real.log (B/a):=Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using haB.le))
  let N:=⌈Real.log (B/a)/Real.log 2⌉₊
  have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hN:Real.log (B/a) ≤ (N:ℝ)*Real.log 2:= (div_le_iff₀ hlog2).1 (Nat.le_ceil _)
  have hNpow:B ≤ a*2^N:=by
    have h:=Real.exp_le_exp.mpr hN
    rw [Real.exp_log (div_pos hB ha),mul_comm (N:ℝ) (Real.log 2),Real.exp_mul,Real.exp_log (by norm_num : (0:ℝ)<2),Real.rpow_natCast] at h
    nlinarith only [(div_le_iff₀ ha).1 h]
  let G:ℕ→ℝ:=fun j=>1-inverseP f (a*2^j)
  have hG0:G 0 ≤ δ/4:=by
    have h:= (inverseP_bounds f hn a ha.le).2.2
    change 1-inverseP f a ≤ a*M at h
    have he:a*M=δ/4:=by dsimp [a]; field_simp
    rw [he] at h
    simpa [G] using h
  have hGN:δ ≤ G N:=by
    have h:=inverseP_mono f B (a*2^N) hNpow
    dsimp [G,Δ] at *
    linarith only [h,hδΔ]
  have hex:∃ k:ℕ,δ ≤ G k:=⟨N,hGN⟩
  let k:=Nat.find hex
  have hk:δ ≤ G k:=Nat.find_spec hex
  have hkN:k ≤ N:=Nat.find_min' hex hGN
  have hkpos:0<k:=by
    by_contra! h
    have he:k=0:=by omega
    rw [he] at hk
    linarith only [hk,hG0,hδ]
  have hprev (j:ℕ) (hj:j<k):G j<δ:=lt_of_not_ge (Nat.find_min hex hj)
  have hGstep (j:ℕ):a*2^(j+1)=2*(a*2^j):=by rw [pow_succ]; ring
  have htel:(∑ j∈Finset.range k,(G (j+1)-G j))=G k-G 0:=by
    induction k with
    | zero=>simp
    | succ k ih=>rw [Finset.sum_range_succ,ih]; ring
  have hchoose:∃ j<k,δ*3/(4*k) ≤ G (j+1)-G j:=by
    by_contra! h
    have he: (∑ j∈Finset.range k,(G (j+1)-G j)) < ∑ _j∈Finset.range k, δ*3/(4*k):=by
      apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hkpos.ne')
      intro j hj
      exact h j (Finset.mem_range.mp hj)
    rw [htel,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
    have hk0:(k:ℝ)≠0:=by positivity
    have heq:(k:ℝ)*(δ*3/(4*k))=δ*3/4:=by field_simp
    rw [heq] at he
    linarith only [he,hk,hG0]
  obtain ⟨j,hjk,hj⟩:=hchoose
  let z:=a*2^j
  have hz:0<z:=by positivity
  have hzB:z ≤ B:=by
    by_contra! h
    have H:=inverseP_mono f B z h.le
    have Hp:=hprev j hjk
    change 1-inverseP f z<δ at Hp
    dsimp [Δ] at hδΔ
    linarith only [H,Hp,hδΔ]
  have hlogratio:Real.log (B/a) ≤ Real.log 8+Real.log (B*M/Δ):=by
    rw [←Real.log_mul (by norm_num : (8:ℝ)≠0) (by positivity : B*M/Δ≠0)]
    apply Real.log_le_log (div_pos hB ha)
    apply (div_le_iff₀ ha).2
    rw [show 8*(B*M/Δ)*a=(2*B*δ)/Δ by dsimp [a]; field_simp; norm_num]
    apply (le_div_iff₀ hΔ0).2
    nlinarith only [mul_le_mul_of_nonneg_left hδlo hB.le]
  have hlogR:Real.log (B*M/Δ) ≤ Real.log (2+B*M/Δ):=Real.log_le_log (by positivity) (by linarith)
  have hloglower:1/2 ≤ Real.log 2:=by
    have hh:=Real.le_log_one_add_of_nonneg (x:=1) (by norm_num)
    norm_num at hh ⊢
    linarith
  have hlog8:Real.log 8=3*Real.log 2:=by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  have hNupper:(N:ℝ)<Real.log (B/a)/Real.log 2+1:=Nat.ceil_lt_add_one (div_nonneg hloga hlog2.le)
  have hL:1 ≤ L:=by dsimp [L]; linarith [Real.log_nonneg (show 1 ≤ 2+B*M/Δ by linarith [show 0 ≤ B*M/Δ by positivity])]
  have hNbound:(N:ℝ) ≤ 4*L:=by
    have hh:Real.log (B/a)/Real.log 2 ≤ 3+2*Real.log (2+B*M/Δ):=by
      apply (div_le_iff₀ hlog2).2
      rw [hlog8] at hlogratio
      have hp:0 ≤ Real.log (2+B*M/Δ):=by linarith [hL]
      nlinarith only [hlogratio,hlogR,mul_le_mul_of_nonneg_right hloglower hp]
    dsimp [L] at *
    linarith
  have hkbound:(k:ℝ) ≤ 4*L:=(by exact_mod_cast hkN : (k:ℝ) ≤ N) |>.trans hNbound
  have hzlo:a ≤ z:=by dsimp [z]; simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)) ha.le
  refine ⟨z,hz,hzB,haD.trans hzlo,?_,?_⟩
  · have h:=hprev j hjk
    change 1-inverseP f z<δ at h
    linarith
  · change δ*3/(4*k) ≤ 1-inverseP f (a*2^(j+1))-(1-inverseP f z) at hj
    rw [hGstep] at hj
    change _ ≤ 1-inverseP f (2*z)-(1-inverseP f z) at hj
    have hh:Δ/(16*L) ≤ δ*3/(4*k):=by
      apply (div_le_div_iff₀ (by positivity : 0<16*L) (by positivity : 0<4*(k:ℝ))).2
      nlinarith only [mul_le_mul_of_nonneg_left hkbound hΔ0.le,mul_le_mul_of_nonneg_right hδlo (show 0 ≤ L by linarith),mul_nonneg hδ.le (show 0 ≤ L by linarith)]
    linarith only [hh,hj]
end YangEvenCuts
