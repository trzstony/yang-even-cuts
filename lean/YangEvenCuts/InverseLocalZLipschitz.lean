import YangEvenCuts.InverseLocalZCenter
import YangEvenCuts.InverseProductPositiveD
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

noncomputable def inverseLocalRatio (D J:ℝ):ℝ:=4*J/(D+Real.sqrt (D^2+4*J))^2

theorem inverseLocalRatio_den_bounds (D J:ℝ) (hD:1/24≤D) (hD1:D≤1) (hJ:0≤J) (hJ1:J≤3):
    1/12≤D+Real.sqrt (D^2+4*J) ∧ D+Real.sqrt (D^2+4*J)≤5:=by
  have hs:0≤Real.sqrt (D^2+4*J):=Real.sqrt_nonneg _
  have hh:=Real.sq_sqrt (show 0≤D^2+4*J by positivity)
  have hsd:D≤Real.sqrt (D^2+4*J):=le_of_sq_le_sq (by linarith only [hh,hJ]) hs
  have hs4:Real.sqrt (D^2+4*J)≤4:=by
    apply le_of_sq_le_sq _ (by norm_num)
    have hD2:D^2≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hD1) (show 0≤1+D by linarith)]
    linarith only [hh,hD2,hJ1]
  constructor <;> linarith

theorem inverseLocalRatio_lipschitz (D E J K e:ℝ)
    (hD:1/24≤D) (hD1:D≤1) (hE:1/24≤E) (hE1:E≤1)
    (hJ:0≤J) (hJ1:J≤3) (hK:0≤K) (hK1:K≤3)
    (he:0≤e) (hDE:|D-E|≤2*e) (hJK:|J-K|≤3*e):
    |inverseLocalRatio D J-inverseLocalRatio E K|≤500000000*e:=by
  let R:=Real.sqrt (D^2+4*J)
  let S:=Real.sqrt (E^2+4*K)
  let r:=D+R
  let s:=E+S
  have hR:0≤R:=Real.sqrt_nonneg _
  have hS:0≤S:=Real.sqrt_nonneg _
  have hR2:R^2=D^2+4*J:=Real.sq_sqrt (by positivity)
  have hS2:S^2=E^2+4*K:=Real.sq_sqrt (by positivity)
  have hRD:D≤R:=le_of_sq_le_sq (by linarith only [hR2,hJ]) hR
  have hSE:E≤S:=le_of_sq_le_sq (by linarith only [hS2,hK]) hS
  have hRS0:1/12≤R+S:=by linarith
  have hdiff:|R^2-S^2|≤16*e:=by
    rw [hR2,hS2,show D^2+4*J-(E^2+4*K)=(D-E)*(D+E)+4*(J-K) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤D+E by linarith),abs_of_nonneg (by norm_num:0≤(4:ℝ))]
    have H1:=mul_le_mul hDE (show D+E≤2 by linarith) (by linarith) (by positivity)
    linarith only [H1,hJK]
  have hRS:|R-S|≤192*e:=by
    rw [show R^2-S^2=(R-S)*(R+S) by ring,abs_mul,abs_of_nonneg (add_nonneg hR hS)] at hdiff
    have hh:=mul_le_mul_of_nonneg_left hRS0 (abs_nonneg (R-S))
    linarith only [hh,hdiff]
  obtain ⟨hr,hr5⟩:=inverseLocalRatio_den_bounds D J hD hD1 hJ hJ1
  obtain ⟨hs,hs5⟩:=inverseLocalRatio_den_bounds E K hE hE1 hK hK1
  change 1/12≤r at hr
  change r≤5 at hr5
  change 1/12≤s at hs
  change s≤5 at hs5
  have hr0:0<r:=by linarith
  have hs0:0<s:=by linarith
  have hrs:|r-s|≤194*e:=by
    change |D+R-(E+S)|≤_
    rw [show D+R-(E+S)=(D-E)+(R-S) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hDE,hRS])
  have hrs2:|s^2-r^2|≤1940*e:=by
    rw [show s^2-r^2=(s-r)*(s+r) by ring,abs_mul,abs_sub_comm s r,abs_of_nonneg (by linarith : 0≤s+r)]
    have H:=mul_le_mul hrs (show s+r≤10 by linarith) (by linarith) (by positivity)
    linarith
  have hs2:s^2≤25:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hs5) (show 0≤s+5 by linarith)]
  have hr2:(1/144:ℝ)≤r^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0≤r+1/12 by linarith)]
  have hs2lo:(1/144:ℝ)≤s^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0≤s+1/12 by linarith)]
  have hden:0<r^2*s^2:=by positivity
  have hdenlo:(1/20736:ℝ)≤r^2*s^2:=by
    have H:=mul_le_mul hr2 hs2lo (by norm_num) (sq_nonneg r)
    linarith
  have hnum:|4*(J-K)*s^2+4*K*(s^2-r^2)|≤24000*e:=by
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg (show 0≤(4:ℝ) by norm_num),abs_of_nonneg hK,abs_of_nonneg (sq_nonneg s)]
    have H1:=mul_le_mul hJK hs2 (sq_nonneg s) (by positivity)
    have H2:=mul_le_mul hK1 hrs2 (abs_nonneg _) (by norm_num : 0≤(3:ℝ))
    nlinarith only [H1,H2,he]
  change |4*J/r^2-4*K/s^2|≤_
  rw [show 4*J/r^2-4*K/s^2=(4*(J-K)*s^2+4*K*(s^2-r^2))/(r^2*s^2) by field_simp; ring,
    abs_div,abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  have hh:=mul_le_mul_of_nonneg_left hdenlo (show 0≤500000000*e by positivity)
  linarith only [hnum,hh,he]

end YangEvenCuts
