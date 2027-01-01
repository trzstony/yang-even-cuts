import YangEvenCuts.WickNormalDecomp

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem normalCoeff_mass {a:ℕ} (v:Form (d+d) a) :
    (∑ h:Fin (a+1),∑ P,‖normalCoeff v h P‖^2)=normSq v := by
  unfold normSq
  calc
    _ = ∑ P:(Σ h:Fin (a+1),DetIndex d h.val×DetIndex d (a-h.val)),‖normalCoeff v P.1 P.2‖^2 :=
      (Fintype.sum_sigma (fun P:(Σ h:Fin (a+1),DetIndex d h.val×DetIndex d (a-h.val))=>‖normalCoeff v P.1 P.2‖^2)).symm
    _ = _ := Fintype.sum_equiv (normalIndexEquiv d a).symm _ _ (fun P=>rfl)

theorem normalCoeff_bound {a:ℕ} (v:Form (d+d) a) (h:Fin (a+1)) :
    Real.sqrt (∑ P,‖normalCoeff v h P‖^2)≤‖gradeEmbed v‖ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _,?_⟩
  rw [gradeEmbed_norm,←normalCoeff_mass]
  exact Finset.single_le_sum (f:=fun i:Fin (a+1)=>∑ P,‖normalCoeff v i P‖^2) (fun i _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (Finset.mem_univ h)

theorem normalChoose_bound (n h k:ℕ) (hn:1≤n+h+k) :
    Real.sqrt (((n+h).choose h:ℝ)*(n.choose k:ℝ))≤(n+h+k:ℕ)^((h+k):ℕ) := by
  have h₁:((n+h).choose h:ℝ)≤(n+h+k:ℝ)^h:=by
    exact (by exact_mod_cast Nat.choose_le_pow (n+h) h : ((n+h).choose h:ℝ)≤(n+h:ℝ)^h).trans
      (pow_le_pow_left₀ (by positivity) (by linarith [show (0:ℝ)≤k by positivity] : (n+h:ℝ)≤n+h+k) _)
  have h₂:(n.choose k:ℝ)≤(n+h+k:ℝ)^k:=by
    exact (by exact_mod_cast Nat.choose_le_pow n k : (n.choose k:ℝ)≤(n:ℝ)^k).trans
      (pow_le_pow_left₀ (by positivity) (by linarith [show (0:ℝ)≤k by positivity,show (0:ℝ)≤h by positivity] : (n:ℝ)≤n+h+k) _)
  have hp:(1:ℝ)≤(n+h+k:ℝ):=by exact_mod_cast hn
  have hR:((n+h).choose h:ℝ)*(n.choose k:ℝ)≤(n+h+k:ℝ)^(h+k):=by
    rw [pow_add]
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
  push_cast
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,hR.trans ?_⟩
  have hP:1≤(n+h+k:ℝ)^(h+k):=one_le_pow₀ hp
  nlinarith

theorem wickFock_normal_bound {a:ℕ} (n:ℕ) (hn:1≤n+a) (v:Form (d+d) a)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE n ξ) :
    ‖wickFock 0 (gradeEmbed v) ξ‖≤(a+1:ℝ)*(n+a:ℝ)^a*‖gradeEmbed v‖*‖ξ‖ := by
  rw [wickFock_normal_decomp,LinearMap.sum_apply]
  calc
    _ ≤ ∑ h:Fin (a+1),‖normalComponent (normalCoeff v h) ξ‖ := norm_sum_le _ _
    _ ≤ ∑ h:Fin (a+1),(n+a:ℝ)^a*‖gradeEmbed v‖*‖ξ‖ := by
      apply Finset.sum_le_sum
      intro h _
      have hK:h.val+(a-h.val)=a:=by have :=h.isLt; omega
      have hC:=normalChoose_bound n h.val (a-h.val) (by omega)
      have he:n+h.val+(a-h.val)=n+a:=by omega
      rw [he,hK] at hC
      push_cast at hC
      have hh:=normalComponent_band_bound n (normalCoeff v h) ξ hξ
      exact hh.trans (by
        rw [mul_comm ((n+a:ℝ)^a) ‖gradeEmbed v‖]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (normalCoeff_bound v h) hC (by positivity) (norm_nonneg _)) (norm_nonneg _))
    _ = _ := by simp; ring

end
end YangEvenCuts
