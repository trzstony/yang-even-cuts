import YangEvenCuts.OneBodyGradeWeight

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
noncomputable local instance realOneBodySlotHilbert (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteOneBodySlotHilbert (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)

theorem maximizing_slot_real_representation {r s t:ℕ}
    (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s))
    (z:HilbertForm (2*(r+s+t)) (2*t)) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t)) :
    ∀ h:HilbertForm (2*(r+s+t)) (2*r),
      (volume3 (WithLp.ofLp h) (WithLp.ofLp y) (WithLp.ofLp z)).re=
      maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t)*⟪x,h⟫_ℝ := by
  let d:=2*(r+s+t)
  let M:=maxVolume d (2*r) (2*s) (2*t)
  have hM:0<M:=maxVolume_pos r s t
  let B:=shiftedVolumeBilin (by omega : 2*r+2*s+2*t=d) M z
  have hbound : ∀ h k,|B h k|≤‖h‖*‖k‖ := by
    intro h k
    have hh:=shiftedVolumeBilin_max_bound (by omega : 2*r+2*s+2*t=d) M hM z hz h k
    change |B h k|≤M/M*‖h‖*‖k‖ at hh
    simpa [div_self hM.ne'] using hh
  have hB:B x y=1 := by
    unfold B
    rw [shiftedVolumeBilin_apply,← volume3_fullVolume,he]
    exact div_self hM.ne'
  have hR:=bilinRiesz_attains B.flip (fun k h=>by simpa [LinearMap.flip_apply,mul_comm] using hbound h k)
    y x hy hx (by exact hB)
  intro h
  have hh:=bilinRiesz_inner B.flip y h
  rw [hR,LinearMap.flip_apply] at hh
  unfold B at hh
  rw [shiftedVolumeBilin_apply,← volume3_fullVolume] at hh
  rw [eq_div_iff hM.ne'] at hh
  linarith [hh]

set_option maxHeartbeats 300000 in
theorem weighted_slot_volume_bound {r s t:ℕ}
    (u v:Fin (2*(r+s+t))→ℝ)
    (hu:∀ i,0<u i) (hv:∀ i,0<v i)
    (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s))
    (z:HilbertForm (2*(r+s+t)) (2*t)) :
    ‖volume3 (weightGrade (fun i=>weightedA (u i) (v i)) (WithLp.ofLp x))
      (weightGrade (fun i=>weightedB (u i) (v i)) (WithLp.ofLp y)) (WithLp.ofLp z)‖^2≤
      (∏ i:Fin (2*(r+s+t)),dilationG (u i))*‖x‖^2*‖y‖^2*‖z‖^2 := by
  let d:=2*(r+s+t)
  let A:=fun i:Fin d=>weightedA (u i) (v i)
  let B:=fun i:Fin d=>weightedB (u i) (v i)
  let X:=gradeEmbed (WithLp.ofLp x)
  let Y:=gradeEmbed (WithLp.ofLp y)
  let Z:=gradeEmbed (WithLp.ofLp z)
  have hX : ‖X‖^2=‖x‖^2 := by
    change ‖gradeEmbed (WithLp.ofLp x)‖^2=_
    rw [gradeEmbed_norm,hilbertForm_normSq]
  have hY : ‖Y‖^2=‖y‖^2 := by
    change ‖gradeEmbed (WithLp.ofLp y)‖^2=_
    rw [gradeEmbed_norm,hilbertForm_normSq]
  have hZ : ‖Z‖^2=‖z‖^2 := by
    change ‖gradeEmbed (WithLp.ofLp z)‖^2=_
    rw [gradeEmbed_norm,hilbertForm_normSq]
  have HW : ‖wedgeFock (fockD A X) (fockD B Y)‖^2≤
      (∏ i:Fin d,dilationG (u i))*‖X‖^2*‖Y‖^2 :=
    weightedWedge_even u v X Y hu hv (gradeEmbed_even _ (even_two_mul _)) (gradeEmbed_even _ (even_two_mul _))
  have HP := pow_le_pow_left₀ (norm_nonneg _) (fullVolume_pair_bound (fockD A X) (fockD B Y) Z) 2
  rw [mul_pow] at HP
  have H := HP.trans (mul_le_mul_of_nonneg_right HW (sq_nonneg _))
  rw [hX,hY,hZ] at H
  have hxw : fockD A X=gradeEmbed (weightGrade A (WithLp.ofLp x)) := (weightGrade_embed A _).symm
  have hyw : fockD B Y=gradeEmbed (weightGrade B (WithLp.ofLp y)) := (weightGrade_embed B _).symm
  rw [hxw,hyw] at H
  change ‖fullVolume (gradeEmbed (weightGrade A (WithLp.ofLp x)))
      (gradeEmbed (weightGrade B (WithLp.ofLp y))) (gradeEmbed (WithLp.ofLp z))‖^2≤_ at H
  rw [← volume3_fullVolume] at H
  exact H

set_option maxHeartbeats 300000 in
theorem maximizing_weighted_slot_bound {r s t:ℕ}
    (u v:Fin (2*(r+s+t))→ℝ) (hu:∀ i,0<u i) (hv:∀ i,0<v i)
    (B:ℝ) (hB:0<B) (hconst:∀ i,weightedB (u i) (v i)=B)
    (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s))
    (z:HilbertForm (2*(r+s+t)) (2*t)) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t)) :
    maximalVolumeSq (2*(r+s+t)) (2*r) (2*s) (2*t)*B^(4*s)*
      ‖gradeWeightedHilbert (fun i=>weightedA (u i) (v i)) x‖^2≤∏ i:Fin (2*(r+s+t)),dilationG (u i) := by
  let A:=fun i=>weightedA (u i) (v i)
  let X:=gradeWeightedHilbert A x
  let M:=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t)
  by_cases hX:‖X‖=0
  · change M^2*B^(4*s)*‖X‖^2≤_
    rw [hX,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
    exact Finset.prod_nonneg (fun _ _=>(dilationG_pos _).le)
  have H:=weighted_slot_volume_bound u v hu hv X y z
  have hBfun:(fun i=>weightedB (u i) (v i))=(fun _=>B):=funext hconst
  rw [hBfun,weightedGrade_const,volume3] at H
  -- commute the real scalar out of the middle factor
  rw [wedge_smul_right,wedge_smul_left,regrade_smul,topCoefficient_smul,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB,hy,hz,one_pow,mul_one,mul_one,mul_pow,← pow_mul] at H
  have hrep:=maximizing_slot_real_representation x y z hx hy hz he (gradeWeightedHilbert A X)
  change (volume3 (weightGrade A (WithLp.ofLp X)) (WithLp.ofLp y) (WithLp.ofLp z)).re=
    M*(Inner.inner ℂ x (gradeWeightedHilbert A (gradeWeightedHilbert A x))).re at hrep
  have hinner : (Inner.inner ℂ x (gradeWeightedHilbert A (gradeWeightedHilbert A x))).re=‖X‖^2 :=
    gradeWeightedHilbert_self_inner A x
  rw [hinner] at hrep
  have hnorm: M*‖X‖^2≤‖volume3 (weightGrade A (WithLp.ofLp X)) (WithLp.ofLp y) (WithLp.ofLp z)‖ := by
    rw [← hrep]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hsq:=pow_le_pow_left₀ (mul_nonneg (maxVolume_nonneg (by omega) (by omega) (by omega)) (sq_nonneg _)) hnorm 2
  have hmerge:= (mul_le_mul_of_nonneg_left hsq (pow_nonneg hB.le (4*s))).trans (by
    simpa [volume3,A,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using H)
  change M^2*B^(4*s)*‖X‖^2≤_
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_ne_zero hX)).mp
  convert hmerge using 1
  ring

end YangEvenCuts
