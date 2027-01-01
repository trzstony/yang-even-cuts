import YangEvenCuts.InverseAttenuation
import YangEvenCuts.InverseGram
import YangEvenCuts.InversePBounds
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {d:ℕ}

theorem inverseReturn_le_norm (f:Reused.Fk (Fin d)) (θ:ℝ):
    majoranaRotationReturn f θ  ≤  ‖f‖^4:=by
  have h:=inverseReturn_displacement f θ
  nlinarith only [h,sq_nonneg ‖blockTensor f f-majoranaRotation d θ (blockTensor f f)‖]

theorem inverseReturn_split (d:ℕ) (hd:0< d) (A:ℕ→ℝ) (h:ℝ):
    ∑ j∈Finset.range (d+1),h^j*A j=A 0+h*A 1+∑ j∈(Finset.range (d+1)).filter (fun j=>2 ≤ j),h^j*A j:=by
  have he:(Finset.range (d+1))=insert 0 (insert 1 ((Finset.range (d+1)).filter (fun j=>2 ≤ j))):=by
    ext j
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_filter]
    omega
  conv_lhs=>rw [he]
  rw [Finset.sum_insert (by simp),Finset.sum_insert (by simp)]
  simp only [pow_zero,one_mul,pow_one]
  ring

theorem inversePhysical_deficit (f:Reused.Fk (Fin d)) (p:ℕ) (hf:InverseFixedParity p f)
    (hd:0< d) (hn:‖f‖=1) (z h Δ D:ℝ) (hz:0<z) (hz1:z ≤ 1/2)
    (hh:0<h) (hhz:h ≤ z) (hP:1/2 ≤ ‖inverseDamp z f‖^2)
    (hΔ:1-‖inverseDamp z f‖^2 ≤ Δ) (hD:D ≤ z*inverseDegreeMean (inverseDamp z f))
    (hM:‖inverseM 1 (inverseDamp z f)‖^2 ≤ ‖inverseDamp z f‖^2*inverseDegreeMean (inverseDamp z f)/2):
    (h/z)*D/8-2*Δ*(h/z)^2 ≤ 1-majoranaRotationReturn f (inverseAngle h):=by
  let P:=‖inverseDamp z f‖^2
  let m:=inverseDegreeMean (inverseDamp z f)
  let A:ℕ→ℝ:=fun j=>‖inverseM j (inverseDamp z f)‖^2
  let s:Finset ℕ:=(Finset.range (d+1)).filter (fun j=>2 ≤ j)
  change 1-P ≤ Δ at hΔ
  change 1/2 ≤ P at hP
  change D ≤ z*m at hD
  change A 1 ≤ P*m/2 at hM
  have hAz:majoranaRotationReturn (inverseAttenuate z z f) (inverseAngle z)=P^2+z*A 1+∑ j∈s,z^j*A j:=by
    rw [inverseAttenuate_return z z hz f p hf,inverseReturn_split d hd]
    change A 0+z*A 1+_ = _
    unfold A P
    rw [inverseM_zero_norm,←pow_mul]
  have hAh:majoranaRotationReturn (inverseAttenuate z h f) (inverseAngle h)=P^2+h*A 1+∑ j∈s,h^j*A j:=by
    rw [inverseAttenuate_return z h hh f p hf,inverseReturn_split d hd]
    change A 0+h*A 1+_ = _
    unfold A P
    rw [inverseM_zero_norm,←pow_mul]
  have ht:∑ j∈s,z^j*A j ≤ 2*Δ:=by
    have hc:=inverseAttenuate_contract z z hz.le le_rfl f
    rw [hn] at hc
    have hu:=inverseReturn_le_norm (inverseAttenuate z z f) (inverseAngle z)
    rw [hAz] at hu
    have hu':‖inverseAttenuate z z f‖^4 ≤ 1:=by rw [←one_pow 4]; exact pow_le_pow_left₀ (norm_nonneg _) hc 4
    have hA:0 ≤ z*A 1:=mul_nonneg hz.le (sq_nonneg _)
    nlinarith only [hu,hu',hA,hΔ,sq_nonneg (1-P)]
  have hnonneg : ∀ j∈s, 0 ≤ A j := by
    intro j hj
    exact sq_nonneg _
  have hdeg : ∀ j∈s, 2 ≤ j := by
    intro j hj
    change j ∈ (Finset.range (d+1)).filter (fun j=>2 ≤ j) at hj
    exact (Finset.mem_filter.mp hj).2
  have htail : (∑ j∈s,h^j*A j) ≤ 2*Δ*(h/z)^2 := inverse_high_tail_bound s A h z Δ hh.le hz hhz hnonneg hdeg ht
  have hgain:=inverseAttenuate_gain z h hh.le (hhz.trans hz1) f
  have hm:0 ≤ m:=by
    unfold m inverseDegreeMean
    exact Finset.sum_nonneg (fun S _=>mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  change P+(3/8)*h*m ≤ ‖inverseAttenuate z h f‖^2 at hgain
  have hh' := inverse_deficit_small_angle P m D Δ h z (‖inverseAttenuate z h f‖^2) (A 1)
    (∑ j∈s,h^j*A j) hP hm hz hh.le hhz hD hgain hM htail
  have hc:=inverseReturn_contract f (inverseAngle h) (z-(1/2)*Real.log (1+h))
    (by linarith [Real.log_le_sub_one_of_pos (show 0<1+h by linarith)]) (Real.arctan_pos.mpr (Real.sqrt_pos.2 hh)) (Real.arctan_lt_pi_div_two _).le
  change ‖inverseAttenuate z h f‖^4-majoranaRotationReturn (inverseAttenuate z h f) (inverseAngle h) ≤ ‖f‖^4-majoranaRotationReturn f (inverseAngle h) at hc
  rw [hAh,hn,one_pow] at hc
  rw [show ‖inverseAttenuate z h f‖^4=(‖inverseAttenuate z h f‖^2)^2 by ring] at hc
  linarith only [hh',hc]
end YangEvenCuts
