import YangEvenCuts.RigidityReferencePerturb
import YangEvenCuts.RigidityFrameBridge
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidityComparable_from_references (r s t:ℕ) (hn:n=r+s+t) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (δ γ e₀ e₁ e₂ ρ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (hrel:δ*(s:ℝ)≤r)
    (hγ:0≤γ) (hγ1:γ<1) (he₀:0≤e₀) (he₁:0≤e₁) (he₂:0≤e₂) (hρ:1≤ρ) (hρ2:ρ≤2)
    (x y z R1 R2 R3:PlaneFock n)
    (hx:sectorGradeSupport r x) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport t z)
    (hR1:sectorGradeSupport r R1) (hR2:sectorGradeSupport s R2) (hR3:sectorGradeSupport t R3)
    (hx1:‖x‖=1) (hy1:‖y‖=1) (hz1:‖z‖=1)
    (ξ1 ξ2 ξ3:ℂ) (hξ1:‖ξ1‖=1) (hξ2:‖ξ2‖=1) (hξ3:‖ξ3‖=1)
    (hclose1:‖rigidityPaired x-ξ1 • R1‖≤e₀)
    (hclose2:‖rigidityPaired y-ξ2 • R2‖≤e₀)
    (hclose3:‖rigidityPaired z-ξ3 • R3‖≤e₀)
    (hsmall:let β:=(1-γ)*δ/16; ‖rigidityOff x‖≤β/32∧‖rigidityOff y‖≤β/32∧‖rigidityOff z‖≤β/32∧
      Real.sqrt e₁+Real.sqrt e₂+2*e₀≤β/16)
    (hmax:‖fullVolume x y z‖=ρ*Real.sqrt (yang r s t))
    (hρmax:maxVolume (2*n) (2*r) (2*s) (2*t)=ρ*Real.sqrt (yang r s t))
    (h12:‖fullVolume R3 (rigidityOff x) (rigidityOff y)‖^2≤yang t r s*
      (rigidityA r s t^2+e₁)*(‖rigidityOff x‖^2*‖rigidityOff y‖^2))
    (h23:‖fullVolume R1 (rigidityOff y) (rigidityOff z)‖^2≤yang r s t*
      (rigidityA s t r^2*(1+e₂))*(‖rigidityOff y‖^2*‖rigidityOff z‖^2))
    (h13:‖fullVolume R2 (rigidityOff x) (rigidityOff z)‖^2≤yang s r t*
      (γ*rigidityA r t s)^2*(‖rigidityOff x‖^2*‖rigidityOff z‖^2)):
    rigidityOff x=0∧rigidityOff y=0∧rigidityOff z=0:=by
  let P1:=rigidityPaired x
  let P2:=rigidityPaired y
  let P3:=rigidityPaired z
  let E1:=rigidityOff x
  let E2:=rigidityOff y
  let E3:=rigidityOff z
  let e:=Real.sqrt e₁+Real.sqrt e₂+2*e₀
  have hrR:0<(r:ℝ):=by exact_mod_cast hr
  have hsR:0<(s:ℝ):=by exact_mod_cast (show 0<s by omega)
  have htR:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have hP1:=rigidityPaired_support r x hx
  have hP2:=rigidityPaired_support s y hy
  have hP3:=rigidityPaired_support t z hz
  have hE1:=rigidityOff_support r x hx
  have hE2:=rigidityOff_support s y hy
  have hE3:=rigidityOff_support t z hz
  have H23:=rigidity_reference_perturb r s t hn R1 P1 E2 E3 hR1 (sectorPairedSupport_grade r P1 hP1) hE2 hE3 ξ1 hξ1 e₀ _ ρ he₀ (by positivity) (by linarith) hclose1 hρmax h23
  have Hρ13:maxVolume (2*n) (2*s) (2*r) (2*t)=ρ*Real.sqrt (yang s r t):=by
    rw [←maxVolume_swap12 (by omega) (by omega) (by omega) (show Even (2*r) from ⟨r,by omega⟩) (show Even (2*s) from ⟨s,by omega⟩),←yang_swap₁₂ r s t]
    exact hρmax
  have Hρ12:maxVolume (2*n) (2*t) (2*r) (2*s)=ρ*Real.sqrt (yang t r s):=by
    rw [←maxVolume_swap12 (d:=2*n) (k:=2*r) (l:=2*t) (m:=2*s) (by omega) (by omega) (by omega) (show Even (2*r) from ⟨r,by omega⟩) (show Even (2*t) from ⟨t,by omega⟩),
      ←maxVolume_swap23 (d:=2*n) (k:=2*r) (l:=2*s) (m:=2*t) (by omega) (by omega) (by omega) (show Even (2*s) from ⟨s,by omega⟩) (show Even (2*t) from ⟨t,by omega⟩),
      ←yang_swap₁₂ r t s,←yang_swap₂₃ r s t]
    exact hρmax
  have H12:=rigidity_reference_perturb t r s (by omega) R3 P3 E1 E2 hR3 (sectorPairedSupport_grade t P3 hP3) hE1 hE2 ξ3 hξ3 e₀ _ ρ he₀ (by positivity) (by linarith) hclose3 Hρ12 h12
  have H13:=rigidity_reference_perturb s r t (by omega) R2 P2 E1 E3 hR2 (sectorPairedSupport_grade s P2 hP2) hE1 hE3 ξ2 hξ2 e₀ _ ρ he₀ (by positivity) (by linarith) hclose2 Hρ13 h13
  rw [←yang_swap₁₂ r t s,←yang_swap₂₃ r s t] at H12
  rw [←yang_swap₁₂ r s t] at H13
  have Hpert:ρ*e₀≤2*e₀:=mul_le_mul_of_nonneg_right hρ2 he₀
  have H12s:Real.sqrt (rigidityA r s t^2+e₁)≤rigidityA r s t+Real.sqrt e₁:=by
    have H:0≤rigidityA r s t:=by unfold rigidityA; positivity
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [Real.sq_sqrt he₁,mul_nonneg H (Real.sqrt_nonneg e₁)]
  have H23s:Real.sqrt (rigidityA s t r^2*(1+e₂))≤rigidityA s t r+Real.sqrt e₂:=by
    have H:0≤rigidityA s t r:=by unfold rigidityA; positivity
    have H1:=rigidityA_le_one s t r hsR htR hrR.le
    have H2:Real.sqrt (1+e₂)≤1+Real.sqrt e₂:=by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [Real.sq_sqrt he₂,Real.sqrt_nonneg e₂]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq H]
    exact (mul_le_mul_of_nonneg_left H2 H).trans (by nlinarith only [mul_le_mul_of_nonneg_right H1 (Real.sqrt_nonneg e₂)])
  have H13s:Real.sqrt ((γ*rigidityA r t s)^2)=γ*rigidityA r t s:=by rw [Real.sqrt_sq (by unfold rigidityA; positivity)]
  have H12':‖fullVolume E1 E2 P3‖≤Real.sqrt (yang r s t)*(rigidityA r s t+e)*‖E1‖*‖E2‖:=by
    rw [sector_fullVolume_swap23 E1 E2 P3 (sectorGradeSupport_even s E2 hE2),
      sector_fullVolume_swap12 E1 P3 E2 (sectorGradeSupport_even r E1 hE1)]
    exact H12.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show Real.sqrt (rigidityA r s t^2+e₁)+ρ*e₀≤rigidityA r s t+e by unfold e; linarith [Real.sqrt_nonneg e₂]) (Real.sqrt_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
  have H23':‖fullVolume P1 E2 E3‖≤Real.sqrt (yang r s t)*(rigidityA s t r+e)*‖E2‖*‖E3‖:=by
    exact H23.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show Real.sqrt (rigidityA s t r^2*(1+e₂))+ρ*e₀≤rigidityA s t r+e by unfold e; linarith [Real.sqrt_nonneg e₁]) (Real.sqrt_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
  have H13':‖fullVolume E1 P2 E3‖≤Real.sqrt (yang r s t)*(γ*rigidityA r t s+e)*‖E1‖*‖E3‖:=by
    rw [sector_fullVolume_swap12 E1 P2 E3 (sectorGradeSupport_even r E1 hE1)]
    exact H13.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show Real.sqrt ((γ*rigidityA r t s)^2)+ρ*e₀≤γ*rigidityA r t s+e by rw [H13s]; unfold e; linarith [Real.sqrt_nonneg e₁,Real.sqrt_nonneg e₂]) (Real.sqrt_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
  have Hmx:‖fullVolume (P1+E1) (P2+E2) (P3+E3)‖=ρ*Real.sqrt (yang r s t):=by
    unfold P1 P2 P3 E1 E2 E3
    rw [←rigidity_split x,←rigidity_split y,←rigidity_split z]
    exact hmax
  exact rigidityComparable_no_offpaired r s t hn hr hrs hst δ γ e ρ hδ hδ1 hrel hγ hγ1 (by unfold e; positivity) hρ hρ2 P1 P2 P3 E1 E2 E3
    hP1 hP2 hP3 hE1 hE2 hE3 (rigidityOff_paired_zero x) (rigidityOff_paired_zero y) (rigidityOff_paired_zero z)
    ((rigiditySplit_norm x).trans (by rw [hx1]; norm_num)) ((rigiditySplit_norm y).trans (by rw [hy1]; norm_num)) ((rigiditySplit_norm z).trans (by rw [hz1]; norm_num))
    hsmall Hmx hρmax H12' H23' H13'

end YangEvenCuts
