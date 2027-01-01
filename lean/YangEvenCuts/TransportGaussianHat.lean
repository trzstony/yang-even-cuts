import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
namespace YangEvenCuts
open MeasureTheory Set
open scoped Interval
set_option maxHeartbeats 300000

noncomputable def transportHat (l:ℤ) (x:ℝ):ℝ:=max 0 (1-|x-(l:ℝ)|)

theorem transportHat_nonneg (l:ℤ) (x:ℝ):0≤transportHat l x:=le_max_left _ _

theorem transportHat_le_one (l:ℤ) (x:ℝ):transportHat l x≤1:=by
  unfold transportHat
  exact max_le (by norm_num) (by linarith [abs_nonneg (x-(l:ℝ))])

theorem transportHat_continuous (l:ℤ):Continuous (transportHat l):=by
  unfold transportHat; fun_prop

theorem transportHat_support (l:ℤ):Function.support (transportHat l)⊆Ioc ((l:ℝ)-1) ((l:ℝ)+1):=by
  intro x hx
  have h:0<transportHat l x:=lt_of_le_of_ne (transportHat_nonneg l x) (Ne.symm hx)
  unfold transportHat at h
  have h':0<1-|x-(l:ℝ)|:=by
    rcases lt_max_iff.mp h with h|h
    · linarith
    · exact h
  have ha:=abs_lt.mp (show |x-(l:ℝ)|<1 by linarith)
  exact ⟨by linarith [ha.1],by linarith [ha.2]⟩

theorem transportHat_left (l:ℤ) (x:ℝ) (hx:(l:ℝ)-1≤x) (hx':x≤l):
    transportHat l x=x-(l:ℝ)+1:=by
  unfold transportHat
  rw [abs_of_nonpos (sub_nonpos.mpr hx'),max_eq_right (by linarith)]
  ring

theorem transportHat_right (l:ℤ) (x:ℝ) (hx:(l:ℝ)≤x) (hx':x≤(l:ℝ)+1):
    transportHat l x=1+(l:ℝ)-x:=by
  unfold transportHat
  rw [abs_of_nonneg (sub_nonneg.mpr hx),max_eq_right (by linarith)]
  ring

theorem transportHat_integral (l:ℤ):(∫ x:ℝ,transportHat l x)=1:=by
  let a:ℝ:=l
  rw [←intervalIntegral.integral_eq_integral_of_support_subset (transportHat_support l)]
  have h₁:IntervalIntegrable (transportHat l) volume (a-1) a:=(transportHat_continuous l).intervalIntegrable _ _
  have h₂:IntervalIntegrable (transportHat l) volume a (a+1):=(transportHat_continuous l).intervalIntegrable _ _
  rw [←intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have hL:(∫ x in a-1..a,transportHat l x)=∫ x in a-1..a,x-a+1:=by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact transportHat_left l x hx.1 hx.2
  have hR:(∫ x in a..a+1,transportHat l x)=∫ x in a..a+1,1+a-x:=by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact transportHat_right l x hx.1 hx.2
  have hlin:IntervalIntegrable (fun x:ℝ=>x-a) volume (a-1) a:=
    (continuous_id.sub continuous_const).intervalIntegrable _ _
  have hId₁:IntervalIntegrable (fun x:ℝ=>x) volume (a-1) a:=continuous_id.intervalIntegrable _ _
  have hId₂:IntervalIntegrable (fun x:ℝ=>x) volume a (a+1):=continuous_id.intervalIntegrable _ _
  rw [hL,hR,intervalIntegral.integral_add hlin intervalIntegrable_const,
    intervalIntegral.integral_sub hId₁ intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_const hId₂]
  simp only [integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem transportHat_integrable (l:ℤ):Integrable (transportHat l) volume:=by
  apply (transportHat_continuous l).integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Icc ((l:ℝ)-1) ((l:ℝ)+1)))
    ((transportHat_support l).trans Ioc_subset_Icc_self)

theorem transportHat_product_integral (l j:ℤ):
    (∫ p:ℝ×ℝ,transportHat l p.1*transportHat j p.2)=1:=by
  change (∫ p:ℝ×ℝ,transportHat l p.1*transportHat j p.2 ∂((volume:Measure ℝ).prod volume))=1
  rw [integral_prod_mul (transportHat l) (transportHat j),transportHat_integral,transportHat_integral,mul_one]
end YangEvenCuts
