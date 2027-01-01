import YangEvenCuts.SubsetShiftResidual
import YangEvenCuts.SubsetCentralSelection
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

noncomputable def subsetCentralRate (r:ℕ) (κ:ℝ):ℝ:=
  16*Real.exp 2*κ*(1+5/Real.sqrt (r:ℝ))+5/Real.sqrt (r:ℝ)

theorem subsetCentral_W_ratio (n r j:ℕ) (hr:100≤r) (hn:3*r≤n)
    (hj:|(j:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+3):
    (|(j:ℝ)-(r:ℝ)|+1)/particleR n r≤5/Real.sqrt (r:ℝ):=by
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hR:0<particleR n r:=(transport_particleR_min (by omega:0<r) (by omega:r<n)).1
  have hR2: (2/3:ℝ)*(r:ℝ)≤particleR n r:=(subsetCentral_R n r (by omega) hn).1
  have hr100:100≤(r:ℝ):=by exact_mod_cast hr
  have hs:0<Real.sqrt (r:ℝ):=Real.sqrt_pos.2 hr0
  have hs10:10≤Real.sqrt (r:ℝ):=le_of_sq_le_sq (by rw [Real.sq_sqrt hr0.le]; nlinarith) hs.le
  apply (div_le_div_iff₀ hR hs).mpr
  have H1:|(j:ℝ)-(r:ℝ)|+1≤3*Real.sqrt (r:ℝ):=by linarith
  have H2:=mul_le_mul_of_nonneg_right H1 hs.le
  have H3:=mul_le_mul_of_nonneg_left hR2 (show 0≤5 by norm_num)
  nlinarith only [H2,H3,Real.sq_sqrt hr0.le]

theorem subsetCentral_rate_bound (n r j:ℕ) (hr:100≤r) (hn:3*r≤n)
    (hj:|(j:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+3) (κ:ℝ) (hκ:0≤κ) (d:ℝ)
    (hd:|d/Real.sqrt (particleR n r)-1|≤16*Real.exp 2*κ*(1+(|(j:ℝ)-(r:ℝ)|+1)/particleR n r)+
        (|(j:ℝ)-(r:ℝ)|+1)/particleR n r):
    |d/Real.sqrt (particleR n r)-1|≤subsetCentralRate r κ:=by
  have H:=subsetCentral_W_ratio n r j hr hn hj
  apply hd.trans
  unfold subsetCentralRate
  nlinarith only [H,mul_le_mul_of_nonneg_left H (show 0≤16*Real.exp 2*κ by positivity)]

theorem subsetCentral_kappa_cap (n r j:ℕ) (hr:100≤r) (hn:3*r≤n)
    (hj:j≤n) (hwin:|(j:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+3):
    pairKappa n j≤4*particleR n r:=by
  let l:ℤ:=(j:ℤ)-r
  have h:=transport_kappa_shift_upper (by omega:0<n) (by omega:r≤n) hj l (by unfold l; omega)
  have hl:(l:ℝ)=(j:ℝ)-(r:ℝ):=by unfold l; push_cast; rfl
  rw [hl] at h
  have hR:0<particleR n r:=(transport_particleR_min (by omega:0<r) (by omega:r<n)).1
  have hR2: (2/3:ℝ)*(r:ℝ)≤particleR n r:=(subsetCentral_R n r (by omega) hn).1
  have hh:=subsetCentral_W_ratio n r j hr hn hwin
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hs:0<Real.sqrt (r:ℝ):=Real.sqrt_pos.2 hr0
  have hr100:100≤(r:ℝ):=by exact_mod_cast hr
  have hs10:10≤Real.sqrt (r:ℝ):=le_of_sq_le_sq (by rw [Real.sq_sqrt hr0.le]; nlinarith) hs.le
  have H:= (div_le_iff₀ hR).mp hh
  have H2:5/Real.sqrt (r:ℝ)≤1/2:= (div_le_iff₀ hs).2 (by linarith)
  nlinarith only [h,H,mul_le_mul_of_nonneg_right H2 hR.le,hR]

end YangEvenCuts
