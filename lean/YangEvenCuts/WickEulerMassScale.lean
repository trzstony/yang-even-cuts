import YangEvenCuts.WickEulerMass
import YangEvenCuts.WickStableNumeric

namespace YangEvenCuts
open scoped BigOperators
section
variable {d q a j:ℕ}

theorem wickEuler_width_small (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (ha:a≤2*wickJ q) :
    (wickClassWidth (wickJ q) (wickM q) j:ℝ)+a≤(q:ℝ)^(1/3:ℝ) := by
  let J:=wickJ q
  let m:=wickM q
  have hq1:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  have hq0:0<(q:ℝ):=by positivity
  have hJ:(J:ℝ)≤(q:ℝ)^(1/1000:ℝ):=Nat.floor_le (by positivity)
  have hm:(m:ℝ)≤(q:ℝ)^(1/20:ℝ):=Nat.floor_le (by positivity)
  have hwd:wickClassWidth J m j≤6*m*J*J:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hwd':(wickClassWidth J m j:ℝ)≤6*(m:ℝ)*(J:ℝ)*(J:ℝ):=by exact_mod_cast hwd
  have ha':(a:ℝ)≤2*(J:ℝ):=by exact_mod_cast ha
  have hpoint:(q:ℝ)^(1/1000:ℝ)≤(q:ℝ)^(52/1000:ℝ):=Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  calc
    _ ≤ 6*(m:ℝ)*(J:ℝ)*(J:ℝ)+2*(J:ℝ):=add_le_add hwd' ha'
    _ ≤ 6*(q:ℝ)^(1/20:ℝ)*(q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(1/1000:ℝ)+2*(q:ℝ)^(1/1000:ℝ):=by gcongr
    _ = 6*(q:ℝ)^(52/1000:ℝ)+2*(q:ℝ)^(1/1000:ℝ):=by
      have he:(q:ℝ)^(1/20:ℝ)*(q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(1/1000:ℝ)=(q:ℝ)^(52/1000:ℝ):=by rw [←Real.rpow_add hq0,←Real.rpow_add hq0]; norm_num
      rw [←he]; ring
    _ ≤ 8*(q:ℝ)^(52/1000:ℝ):=by linarith
    _ ≤ (q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(52/1000:ℝ):=by gcongr; linarith
    _ = (q:ℝ)^(53/1000:ℝ):=by rw [←Real.rpow_add hq0]; norm_num
    _ ≤ _:=Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)

theorem wickEuler_width_relative (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (S₀:ℝ) (hS:(q:ℝ)/2≤2*S₀) :
    (q:ℝ)^(1/3:ℝ)≤2*S₀*(q:ℝ)^(-(2/5:ℝ)) := by
  have hq1:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  have hq0:0<(q:ℝ):=by positivity
  have hp:(q:ℝ)^(1/3:ℝ)≤(q:ℝ)^(3/5-1/1000:ℝ):=Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  have h2:2≤(q:ℝ)^(1/1000:ℝ):=by linarith
  have hh:2*(q:ℝ)^(1/3:ℝ)≤(q:ℝ)^(3/5:ℝ):=by
    calc
      _ ≤ (q:ℝ)^(1/1000:ℝ)*(q:ℝ)^(3/5-1/1000:ℝ):=by gcongr
      _ = _:=by rw [←Real.rpow_add hq0]; congr 1 <;> ring
  calc
    _ ≤ (q:ℝ)^(3/5:ℝ)/2:=by linarith
    _ = ((q:ℝ)/2)*(q:ℝ)^(-(2/5:ℝ)):=by
      have he:(q:ℝ)^(3/5:ℝ)=(q:ℝ)*(q:ℝ)^(-(2/5:ℝ)):=by conv_lhs => rw [show (3/5:ℝ)=1+(-(2/5:ℝ)) by norm_num,Real.rpow_add hq0,Real.rpow_one]
      rw [he]; ring
    _ ≤ _:=by gcongr

theorem wickEuler_actual_mass_bound (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b S₀:ℝ) (hb:0≤b) (hb':b≤1) (hbd:b*(d:ℝ)=q)
    (hS:2*S₀=b*(1-b)*(d:ℝ)) (hSq:(q:ℝ)/2≤2*S₀)
    (ha:a≤2*wickJ q) (Tests:Set (WickOp d)) (ξ:Reused.Fk (Fin d))
    (hξ:WickTestClass q (wickJ q) (wickM q) j Tests ξ) (v:Form (d+d) a) :
    wickEulerMass b (wickFock b (gradeEmbed v) ξ) ≤
      2*S₀*(1+(q:ℝ)^(-(2/5:ℝ)))*‖wickFock b (gradeEmbed v) ξ‖^2 := by
  let W:=wickClassWidth (wickJ q) (wickM q) j
  let x:=wickFock b (gradeEmbed v) ξ
  have hupper:=wickFock_support_upper b (q+W) v ξ hξ.2.1
  have hlower:=wickFock_support_lower b (q-W) v ξ hξ.2.2.1
  have hx:∀ S:Finset (Fin d),x S≠0→|(S.card:ℝ)-b*(d:ℝ)|≤(W:ℝ)+a:=by
    intro S hne
    rw [hbd,abs_le]
    have hu:S.card≤q+W+a:=le_of_not_gt (fun h=>hne (hupper S h))
    have hl:q-W-a≤S.card:=le_of_not_gt (fun h=>hne (hlower S h))
    have hu':(S.card:ℝ)≤(q:ℝ)+W+a:=by exact_mod_cast hu
    have hl':q≤S.card+W+a:=by omega
    have hl'':(q:ℝ)≤(S.card:ℝ)+W+a:=by exact_mod_cast hl'
    constructor <;> linarith
  have h:=wickEuler_mass_band b S₀ ((W:ℝ)+a) hb hb' hS x hx
  have hnum:2*S₀+((W:ℝ)+a)≤2*S₀*(1+(q:ℝ)^(-(2/5:ℝ))):=by
    nlinarith only [(wickEuler_width_small (j:=j) hq hlarge ha).trans (wickEuler_width_relative hq hlarge S₀ hSq)]
  exact h.trans (mul_le_mul_of_nonneg_right hnum (sq_nonneg _))

end
end YangEvenCuts
