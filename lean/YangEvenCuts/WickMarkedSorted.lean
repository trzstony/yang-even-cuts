import YangEvenCuts.WickIndependentExpectation
import YangEvenCuts.WickMarkedNumeric

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {κ:Type*} [Fintype κ] [DecidableEq κ]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem wickSorted_inner_bound (V:E) (Y:E) (δ:ℝ) (hδ:0≤δ)
    (hV:‖V‖≤1) (hY:‖Y‖≤max ‖V‖ δ) :
    ‖Inner.inner ℂ V Y‖≤‖V‖^2+δ := by
  calc
    _ ≤ ‖V‖*‖Y‖:=norm_inner_le_norm _ _
    _ ≤ ‖V‖*max ‖V‖ δ:=mul_le_mul_of_nonneg_left hY (norm_nonneg _)
    _ ≤ ‖V‖*(‖V‖+δ):=mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith [norm_nonneg V])) (norm_nonneg _)
    _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_right hV hδ]

theorem wickSorted_expect_bound (g:ι→ℝ) (hg:∀ i,0≤g i) (hs:∑ i,g i=1)
    (V Y:(κ→ι)→E) (δ:ℝ) (hδ:0≤δ)
    (hV:∀ f,‖V f‖≤1) (hY:∀ f,‖Y f‖≤max ‖V f‖ δ) :
    ‖wickIndependentExpect g (fun f=>Inner.inner ℂ (V f) (Y f))‖≤
      (∑ f:κ→ι,wickIndependentWeight g f*‖V f‖^2)+δ := by
  classical
  unfold wickIndependentExpect
  calc
    _ ≤ ∑ f:κ→ι,‖(wickIndependentWeight g f:ℂ)*Inner.inner ℂ (V f) (Y f)‖:=norm_sum_le _ _
    _ ≤ ∑ f:κ→ι,wickIndependentWeight g f*(‖V f‖^2+δ):=by
      apply Finset.sum_le_sum
      intro f _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wickIndependentWeight_nonneg g hg f)]
      exact mul_le_mul_of_nonneg_left (wickSorted_inner_bound (V f) (Y f) δ hδ (hV f) (hY f)) (wickIndependentWeight_nonneg g hg f)
    _ = _:=by simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,wickIndependentWeight_sum g hs,one_mul]

section
variable {s:ℕ}

theorem wickSorted_double_average (U:(Fin s→ι)→E) (f:Fin s→ι) (T:E→ₗ[ℂ] E) :
    ((s.factorial:ℂ)⁻¹)^2*
       (∑ e:Equiv.Perm (Fin s),∑ e':Equiv.Perm (Fin s),
        Inner.inner ℂ (U (f∘e)) (T (U (f∘e'))))=
    Inner.inner ℂ (wickSymmetricVector U f) (T (wickSymmetricVector U f)) := by
  unfold wickSymmetricVector
  rw [map_smul,map_sum,inner_smul_left,inner_smul_right,sum_inner]
  simp only [inner_sum]
  rw [show (starRingEnd ℂ) ((s.factorial:ℂ)⁻¹)=(s.factorial:ℂ)⁻¹ by simp]
  ring

theorem wickSymmetricVector_norm_le_one (U:(Fin s→ι)→E) (f:Fin s→ι)
    (h:∀ e:Equiv.Perm (Fin s),‖U (f∘e)‖≤1) :
    ‖wickSymmetricVector U f‖≤1 := by
  have hfac:0<(s.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos s
  rw [wickSymmetricVector,norm_smul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (s.factorial:ℝ)⁻¹*(∑ e:Equiv.Perm (Fin s),‖U (f∘e)‖):=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hfac.le)
    _ ≤ (s.factorial:ℝ)⁻¹*(∑ _e:Equiv.Perm (Fin s),(1:ℝ)):=by
      gcongr with e _; exact h e
    _ = 1:=by simp [Fintype.card_perm,hfac.ne']

end
end
end YangEvenCuts
