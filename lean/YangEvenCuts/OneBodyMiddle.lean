import YangEvenCuts.OneBodyAllTilts
import YangEvenCuts.MaximumSymmetry
import YangEvenCuts.EnvelopeTransferMax

namespace YangEvenCuts
open scoped BigOperators

theorem oneBody_all_maximizer_general {r s t d:ℕ} (hd:d=2*(r+s+t))
    (hr:0<r) (hs:0<s) (ht:0<t) (hst:s≤t)
    (x:HilbertForm d (2*r)) (y:HilbertForm d (2*s)) (z:HilbertForm d (2*t))
    (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(fullVolume (gradeEmbed (WithLp.ofLp x)) (gradeEmbed (WithLp.ofLp y)) (gradeEmbed (WithLp.ofLp z))).re=maxVolume d (2*r) (2*s) (2*t))
    (θ:Fin d→ℝ) :
    let a:=slotFraction (r+s+t) r
    let b:=slotFraction (r+s+t) s
    let c:=slotFraction (r+s+t) t
    let γ:=oneBodyGamma b c
    tiltNormSq θ x≤weightedEnvelope r s t/maximalVolumeSq d (2*r) (2*s) (2*t)*
      Real.exp (2*a*(∑ i:Fin d,θ i)+16/γ^2*(∑ i:Fin d,(θ i)^2)) := by
  subst d
  rw [← volume3_fullVolume] at he
  exact oneBody_all_maximizer hr hs ht hst x y z hx hy hz he θ

/-- Squared norm of the centered diagonal one-body exponential on the
actual determinant coefficients. -/
noncomputable def centeredOneBodyNormSq {d k:ℕ} (a:ℝ) (θ:Fin d→ℝ)
    (x:HilbertForm d k) : ℝ :=
  Real.exp (-2*a*(∑ i,θ i))*tiltNormSq θ x

theorem centeredOneBodyNormSq_formula {d k:ℕ} (a:ℝ) (θ:Fin d→ℝ) (x:HilbertForm d k) :
    centeredOneBodyNormSq a θ x=
      ∑ I:DetIndex d k,Real.exp (2*((∑ i∈I.val,θ i)-a*(∑ i,θ i)))*‖x I‖^2 := by
  rw [centeredOneBodyNormSq,tiltNormSq_formula,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem oneBody_middle_diagonal {r s t:ℕ}
    (hr:0<r) (hs:0<s) (ht:0<t) (hrt:r≤t)
    (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t))
    (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t))
    (θ:Fin (2*(r+s+t))→ℝ) :
    let a:=slotFraction (r+s+t) s
    let b:=slotFraction (r+s+t) r
    let c:=slotFraction (r+s+t) t
    let γ:=oneBodyGamma b c
    centeredOneBodyNormSq a θ y≤weightedEnvelope r s t/maximalVolumeSq (2*(r+s+t)) (2*r) (2*s) (2*t)*
      Real.exp (16/γ^2*(∑ i,(θ i)^2)) := by
  let d:=2*(r+s+t)
  have hmax:=maxVolume_swap12 (by omega : 2*r≤d) (by omega : 2*s≤d) (by omega : 2*t≤d)
    (even_two_mul r) (even_two_mul s)
  rw [volume3_fullVolume,fullVolume_swap12 _ _ _ (even_two_mul r),hmax] at he
  have h:=oneBody_all_maximizer_general (r:=s) (s:=r) (t:=t) (d:=d) (by omega)
    hs hr ht hrt y x z hy hx hz he θ
  dsimp only at h
  rw [show s+r+t=r+s+t by omega,← weightedEnvelope_swap12 r s t,
    show maximalVolumeSq d (2*s) (2*r) (2*t)=maximalVolumeSq d (2*r) (2*s) (2*t) by
      unfold maximalVolumeSq; rw [hmax]] at h
  dsimp only
  unfold centeredOneBodyNormSq
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  ring

end YangEvenCuts
