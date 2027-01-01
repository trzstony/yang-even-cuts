import YangEvenCuts.InverseLVolume
namespace YangEvenCuts
open scoped InnerProductSpace
set_option maxHeartbeats 400000

theorem inverse_even_fixed {d:ℕ} (f:Reused.Fk (Fin d)) (hf:IsEvenFock f):
    InverseFixedParity 0 f:=by
  intro S hs
  apply hf S
  rw [Nat.even_iff]
  simpa using hs

theorem inverse_initial_return (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t)
    (x y z:PlaneFock (r+s+t)) (hx:IsEvenFock x) (hy:IsEvenFock y)
    (hnx:‖x‖≤1) (hnz:‖z‖≤1):
    let n:=r+s+t
    let a:ℝ:=(r:ℝ)/n
    let b:ℝ:=(s:ℝ)/n
    let c:ℝ:=(t:ℝ)/n
    let v:=fractionU₂ a b c
    ‖transportWeightedVolume r s t x y z‖^4≤
      (⟪blockTensor y y,physicalRotationWeighted (fun _=>v) Finset.univ (blockTensor y y)⟫_ℂ).re:=by
  dsimp only
  let n:=r+s+t
  let a:ℝ:=(r:ℝ)/n
  let b:ℝ:=(s:ℝ)/n
  let c:ℝ:=(t:ℝ)/n
  let u:=fractionU a b c
  let v:=fractionU₂ a b c
  have ha:0<a:=by unfold a; positivity
  have hb:0<b:=by unfold b; positivity
  have hc:0<c:=by unfold c; positivity
  have hu:0<u:=by unfold u fractionU; positivity
  have hv:0<v:=by unfold v fractionU₂; positivity
  have HL:‖transportWeightedVolume r s t x y z‖ ≤ inverseL u v x y:=
    (inverseL_volume_bound r s t hr hs ht x y z).trans (by
      exact (mul_le_mul_of_nonneg_left hnz (inverseL_nonneg u v x y)).trans_eq (mul_one _))
  apply (pow_le_pow_left₀ (norm_nonneg _) HL 4).trans
  have hfix:=inverse_even_fixed y hy
  rw [inverseH_real_return v y 0 hfix,Complex.ofReal_re]
  exact inverseL_four_le_return u v hu hv x y (inverse_even_fixed x hx) hfix hnx
end YangEvenCuts
