import YangEvenCuts.WickMarkedBudget

namespace YangEvenCuts
open scoped BigOperators
section
variable {X η:Type*} [Fintype η]

theorem wickMarked_average_difference (F:List X→ℂ) (L:List X) (T:η→List X)
    (hη:0<Fintype.card η) (C:ℝ) (h:∀ i,‖F L-F (T i)‖≤C) :
    ‖F L-(Fintype.card η:ℂ)⁻¹*(∑ i,F (T i))‖≤C := by
  have hc:0<(Fintype.card η:ℝ):=by exact_mod_cast hη
  have hc':(Fintype.card η:ℂ)≠0:=by exact_mod_cast hη.ne'
  have he:F L-(Fintype.card η:ℂ)⁻¹*(∑ i,F (T i))=
      (Fintype.card η:ℂ)⁻¹*(∑ i:η,(F L-F (T i))):=by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_sub,←mul_assoc,inv_mul_cancel₀ hc',one_mul]
  rw [he,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card η:ℝ)⁻¹*(∑ i:η,‖F L-F (T i)‖):=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc.le)
    _ ≤ (Fintype.card η:ℝ)⁻¹*(∑ _i:η,C):=by gcongr with i _; exact h i
    _ = _:=by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]

/-- Once the touched-pair conditional commutator errors and the sorted
average have been established, the paper's numerical induction closes. -/
theorem wickMarked_induction_step {q:ℕ} (hq:2≤q) (hbig:600002≤(q:ℝ)^(1/1000:ℝ))
    {lam:ℝ} (hl:0≤lam) {s:ℕ} (hs:0<s) (hsm:s≤wickM q)
    (fixed:X→Bool) (L:List X) (T:η→List X) (hη:0<Fintype.card η)
    (hn:L.Nodup) (hL:L.length≤2*wickM q)
    (hp:∀ i,L.Perm (T i)) (hf:∀ i,L.filter fixed=(T i).filter fixed)
    (F:List X→ℂ)
    (hlocal:∀ U V:List X,L.Perm U→WickMarkedMove fixed U V→
      ‖F U-F V‖≤(q:ℝ)^(-(2/5:ℝ))*
        max (wickMarkedBudget (wickM q) (wickFamilyBeta (wickM q) lam) (s-1))
            (wickMarkedBudget (wickM q) (wickFamilyBeta (wickM q) lam) (s-2)))
    (hsort:‖(Fintype.card η:ℂ)⁻¹*(∑ i,F (T i))‖≤
      (Real.exp 1*(lam+1/(s:ℝ)))^s+wickDelta q) :
    ‖F L‖≤wickMarkedBudget (wickM q) (wickFamilyBeta (wickM q) lam) s := by
  let β:=wickFamilyBeta (wickM q) lam
  let B:=wickMarkedBudget (wickM q) β s
  let C:=(q:ℝ)^(-(2/5:ℝ))*max (wickMarkedBudget (wickM q) β (s-1)) (wickMarkedBudget (wickM q) β (s-2))
  have hm:32≤wickM q:=(wickMarked_m_range hq hbig).1
  have hβ:0<β:=wickFamilyBeta_pos (by omega) hl
  have hC:0≤C:=mul_nonneg (Real.rpow_nonneg (by positivity) _) ((wickMarkedBudget_pos _ _ hβ).le.trans (le_max_left _ _))
  have hB:0<B:=wickMarkedBudget_pos _ _ hβ
  have hdiff:∀ i,‖F L-F (T i)‖≤B/4:=by
    intro i
    have hh:=wickMarked_sort_telescope fixed L (T i) hn (hp i) (hf i) F C hC hlocal
    exact hh.trans (wickMarkedBudget_telescope_slack hq hbig hl hs hL)
  have hmean:=wickMarked_average_difference F L T hη (B/4) hdiff
  have hsort':‖(Fintype.card η:ℂ)⁻¹*(∑ i,F (T i))‖≤B/2:=
    hsort.trans (wickMarkedBudget_sorted_slack hq hbig hl hs hsm)
  have he:F L=(F L-(Fintype.card η:ℂ)⁻¹*(∑ i,F (T i)))+
      (Fintype.card η:ℂ)⁻¹*(∑ i,F (T i)):=by ring
  change ‖F L‖≤B
  rw [he]
  exact (norm_add_le _ _).trans (by linarith)

end
end YangEvenCuts
