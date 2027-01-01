import YangEvenCuts.WickDerivativeBound
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace YangEvenCuts
open scoped BigOperators

theorem weighted_sum_square {ι:Type*} (S:Finset ι) (f g:ι→ℝ) (hf:∀ i∈S,0≤f i) :
    (∑ i∈S,f i*g i)^2≤(∑ i∈S,f i)*(∑ i∈S,f i*(g i)^2) := by
  have hh:=Finset.sum_mul_sq_le_sq_mul_sq S (fun i=>Real.sqrt (f i)) (fun i=>Real.sqrt (f i)*g i)
  have h1:(∑ i∈S,Real.sqrt (f i)*(Real.sqrt (f i)*g i))=∑ i∈S,f i*g i := by
    apply Finset.sum_congr rfl; intro i hi
    rw [←mul_assoc,←pow_two,Real.sq_sqrt (hf i hi)]
  have h2:(∑ i∈S,(Real.sqrt (f i))^2)=∑ i∈S,f i:=Finset.sum_congr rfl fun i hi=>Real.sq_sqrt (hf i hi)
  have h3:(∑ i∈S,(Real.sqrt (f i)*g i)^2)=∑ i∈S,f i*(g i)^2:=by
    apply Finset.sum_congr rfl; intro i hi
    rw [mul_pow,Real.sq_sqrt (hf i hi)]
  rw [h1,h2,h3] at hh
  exact hh

noncomputable def finiteConv (m:ℕ) (f g:ℕ→ℝ) (h:ℕ):ℝ :=
  ∑ l∈Finset.range (m+1),f l*(if l≤h then g (h-l) else 0)

theorem finiteConv_range (m h:ℕ) (f g:ℕ→ℝ) (hh:h≤m) :
    finiteConv m f g h=∑ l∈Finset.range (h+1),f l*g (h-l) := by
  classical
  unfold finiteConv
  simp_rw [mul_ite,mul_zero]
  rw [←Finset.sum_filter]
  congr 1
  ext l
  simp
  omega

theorem finiteConv_l2 (m:ℕ) (f g:ℕ→ℝ) (hf:∀ l,0≤f l) :
    (∑ h∈Finset.range (m+1),(finiteConv m f g h)^2)≤
      (∑ l∈Finset.range (m+1),f l)^2*(∑ h∈Finset.range (m+1),g h^2) := by
  classical
  let S:=Finset.range (m+1)
  have hs (l:ℕ) : (∑ h∈S,(if l≤h then g (h-l) else 0)^2)≤∑ h∈S,g h^2 := by
    simp only [ite_pow,zero_pow (by norm_num : 2≠0)]
    rw [←Finset.sum_filter]
    have hsum : (∑ h∈S.filter (fun h=>l≤h),g (h-l)^2) =
        ∑ k∈(S.filter (fun h=>l≤h)).image (fun h=>h-l),g k^2:=by
      rw [Finset.sum_image]
      intro x hx y hy hxy
      have hxl: l≤x:=(Finset.mem_filter.mp hx).2
      have hyl: l≤y:=(Finset.mem_filter.mp hy).2
      change x-l=y-l at hxy
      omega
    rw [hsum]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨h,hh,rfl⟩:=Finset.mem_image.mp hx
      have hS: h∈S:=(Finset.mem_filter.mp hh).1
      simp [S] at hS ⊢
      omega
    · intro i hi _
      positivity
  change (∑ h∈S,(finiteConv m f g h)^2)≤_
  calc
    _ ≤ ∑ h∈S,(∑ l∈S,f l)*(∑ l∈S,f l*(if l≤h then g (h-l) else 0)^2):=by
      apply Finset.sum_le_sum
      intro h _
      exact weighted_sum_square S f _ (fun i _=>hf i)
    _ = (∑ l∈S,f l)*(∑ l∈S,f l*(∑ h∈S,(if l≤h then g (h-l) else 0)^2)):=by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ (∑ l∈S,f l)*(∑ l∈S,f l*(∑ h∈S,g h^2)):=by
      apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun i _=>hf i)
      apply Finset.sum_le_sum
      intro l _
      exact mul_le_mul_of_nonneg_left (hs l) (hf l)
    _ = _:=by rw [←Finset.sum_mul,pow_two,mul_assoc]

end YangEvenCuts
