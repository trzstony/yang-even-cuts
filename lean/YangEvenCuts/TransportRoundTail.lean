import YangEvenCuts.TransportRoundInterpolation
import Mathlib.MeasureTheory.Function.Floor
namespace YangEvenCuts
open scoped BigOperators
open MeasureTheory Set
set_option maxHeartbeats 400000

theorem transportRoundClamp_abs (m l:ℤ) (hm:0≤m):
    |(transportRoundClamp m l:ℝ)|≤|(l:ℝ)|:=by
  by_cases hl:l< -m
  · rw [transportRoundClamp_lower m l hm hl.le]
    push_cast
    rw [abs_neg,abs_of_nonneg (by exact_mod_cast hm),abs_of_nonpos (by exact_mod_cast (show l≤0 by omega))]
    have hh:(l:ℝ) < -(m:ℝ):=by exact_mod_cast hl
    linarith
  · by_cases hh:m<l
    · rw [transportRoundClamp_upper m l hm hh.le]
      rw [abs_of_nonneg (by exact_mod_cast hm),abs_of_nonneg (by exact_mod_cast (show 0≤l by omega))]
      exact_mod_cast hh.le
    · rw [transportRoundClamp_eq m l (by omega) (by omega)]

theorem transportRoundWeight_support (m l:ℤ) (hm:0≤m) (x:ℝ) (h:transportRoundWeight m l x≠0):
    |(l:ℝ)|≤|x|+1:=by
  have hc:transportRoundClamp m ⌊x⌋=l ∨ transportRoundClamp m (⌊x⌋+1)=l:=by
    by_contra hh
    push_neg at hh
    apply h
    simp [transportRoundWeight,hh]
  have hx:((⌊x⌋:ℤ):ℝ)≤x:=Int.floor_le x
  have hx':x<((⌊x⌋:ℤ):ℝ)+1:=Int.lt_floor_add_one x
  rcases hc with hc|hc
  · rw [←hc]
    apply (transportRoundClamp_abs m _ hm).trans
    calc
      _=|x+((⌊x⌋:ℤ):ℝ)-x|:=by ring_nf
      _=|x+(((⌊x⌋:ℤ):ℝ)-x)|:=by rw [add_sub_assoc]
      _≤|x|+|((⌊x⌋:ℤ):ℝ)-x|:=abs_add_le _ _
      _≤|x|+1:=by rw [abs_of_nonpos (sub_nonpos.mpr hx)]; linarith
  · rw [←hc]
    apply (transportRoundClamp_abs m _ hm).trans
    push_cast
    calc
      _=|x+(((⌊x⌋:ℤ):ℝ)+1-x)|:=by ring_nf
      _≤|x|+|((⌊x⌋:ℤ):ℝ)+1-x|:=abs_add_le _ _
      _≤|x|+1:=by rw [abs_of_nonneg (show 0≤((⌊x⌋:ℤ):ℝ)+1-x by linarith)]; linarith

theorem transportRoundWeight_tail_pointwise (m:ℤ) (hm:0≤m) (L x:ℝ):
    (∑ l∈(Finset.Icc (-m) m).filter (fun l:ℤ=>L < |(l:ℝ)|),transportRoundWeight m l x)≤
      if L-1≤|x| then 1 else 0:=by
  by_cases h:L-1≤|x|
  · rw [if_pos h]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun l _ _=>transportRoundWeight_nonneg m l x)).trans_eq
      (transportRoundWeight_sum m hm x)
  · rw [if_neg h]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro l hl
    by_contra hne
    have hh:=transportRoundWeight_support m l hm x hne
    have hL: L < |(l:ℝ)|:=(Finset.mem_filter.mp hl).2
    apply h
    linarith

theorem transportRoundWeight_measurable (m l:ℤ):Measurable (transportRoundWeight m l):=by
  unfold transportRoundWeight transportRoundClamp transportFrac
  have hf:Measurable (fun x:ℝ=>⌊x⌋):=Int.measurable_floor
  have h₁:MeasurableSet {x:ℝ|max (-m) (min m ⌊x⌋)=l}:=measurableSet_eq_fun (measurable_const.max (measurable_const.min hf)) measurable_const
  have h₂:MeasurableSet {x:ℝ|max (-m) (min m (⌊x⌋+1))=l}:=measurableSet_eq_fun (measurable_const.max (measurable_const.min (hf.add_const 1))) measurable_const
  have hg:Measurable (fun x:ℝ=>x-(⌊x⌋:ℝ)):=measurable_id.sub ((show Measurable (fun z:ℤ=>(z:ℝ)) from measurable_of_countable _).comp hf)
  exact ((measurable_const.sub hg).ite h₁ measurable_const).fun_add (hg.ite h₂ measurable_const)
end YangEvenCuts
