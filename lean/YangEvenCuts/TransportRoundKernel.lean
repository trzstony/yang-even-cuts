import YangEvenCuts.TransportGaussianHat
import YangEvenCuts.TransportInterpolation
namespace YangEvenCuts
open scoped BigOperators
open Set
set_option maxHeartbeats 400000
noncomputable def transportRoundClamp (m l:ℤ):ℤ:=max (-m) (min m l)

noncomputable def transportRoundWeight (m l:ℤ) (x:ℝ):ℝ:=
  (if transportRoundClamp m ⌊x⌋=l then 1-transportFrac x else 0)+
  (if transportRoundClamp m (⌊x⌋+1)=l then transportFrac x else 0)

theorem transportRoundClamp_mem (m l:ℤ) (hm:0≤m):transportRoundClamp m l∈Finset.Icc (-m) m:=by
  rw [Finset.mem_Icc]
  exact ⟨le_max_left _ _,max_le (by omega) (min_le_left _ _)⟩

theorem transportRoundWeight_nonneg (m l:ℤ) (x:ℝ):0≤transportRoundWeight m l x:=by
  unfold transportRoundWeight
  have h:=transportFrac_bounds x
  split_ifs <;> linarith

theorem transportRoundWeight_sum (m:ℤ) (hm:0≤m) (x:ℝ):
    ∑ l∈Finset.Icc (-m) m,transportRoundWeight m l x=1:=by
  classical
  unfold transportRoundWeight
  simp_rw [eq_comm (a:=transportRoundClamp m ⌊x⌋),eq_comm (a:=transportRoundClamp m (⌊x⌋+1))]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']
  simp [transportRoundClamp_mem m _ hm]

theorem transportHat_raw (l:ℤ) (x:ℝ):
    transportHat l x=(if ⌊x⌋=l then 1-transportFrac x else 0)+
      (if ⌊x⌋+1=l then transportFrac x else 0):=by
  let k:=⌊x⌋
  have hx:(k:ℝ)≤x:=Int.floor_le x
  have hx':x<(k:ℝ)+1:=Int.lt_floor_add_one x
  have hfrac:transportFrac x=x-(k:ℝ):=rfl
  change transportHat l x=(if k=l then 1-transportFrac x else 0)+
    (if k+1=l then transportFrac x else 0)
  by_cases h₁:k=l
  · subst l
    rw [transportHat_right _ _ hx hx'.le,hfrac,if_pos rfl,if_neg (by omega),add_zero]
    ring
  · by_cases h₂:k+1=l
    · subst l
      rw [if_neg h₁,if_pos rfl,zero_add,hfrac]
      have hh:((k+1:ℤ):ℝ)=(k:ℝ)+1:=by push_cast; ring
      rw [transportHat_left _ _ (by rw [hh]; linarith) (by rw [hh]; linarith),hh]
      ring
    · rw [if_neg h₁,if_neg h₂,add_zero]
      unfold transportHat
      apply max_eq_left
      have hl:l<k ∨ k+1<l:=by omega
      rcases hl with hl|hl
      · have h:(l:ℝ)+1≤k:=by exact_mod_cast (show l+1≤k by omega)
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have h:(k:ℝ)+2≤l:=by exact_mod_cast (show k+2≤l by omega)
        rw [abs_of_nonpos (by linarith)]
        linarith

theorem transportRoundClamp_interior_iff (m l q:ℤ) (hl:-m<l) (hl':l<m):
    transportRoundClamp m q=l↔q=l:=by
  unfold transportRoundClamp
  constructor
  · intro h
    have h₀:-m<min m q:=by
      by_contra hh
      push_neg at hh
      rw [max_eq_left hh] at h
      omega
    rw [max_eq_right h₀.le] at h
    by_cases hq:q≤m
    · rwa [min_eq_right hq] at h
    · rw [min_eq_left (le_of_not_ge hq)] at h
      omega
  · intro h
    subst q
    rw [min_eq_right hl'.le,max_eq_right hl.le]

theorem transportRoundWeight_interior (m l:ℤ) (hl:-m<l) (hl':l<m) (x:ℝ):
    transportRoundWeight m l x=transportHat l x:=by
  unfold transportRoundWeight
  simp only [transportRoundClamp_interior_iff m l _ hl hl',transportHat_raw]
end YangEvenCuts
