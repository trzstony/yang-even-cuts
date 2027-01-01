import YangEvenCuts.V3MarkedPhysicalSorted
import YangEvenCuts.WickPositiveFamilyPhysical

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {n a L:ℕ}
set_option maxHeartbeats 1000000
theorem v3Physical_positive_family (b B α S μ:ℝ) (w₀:Form (2*n) 2) {p q j:ℕ}
    (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ p)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n:ℕ):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ p:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (ha:a≤L) (haJ:a≤2*wickJ p) (he:Even a)
    (ξ:PlaneFock n) (hξ:V3TestClass p q (wickJ p) (wickM p) j (wickPhysicalTests b α S μ w₀) ξ)
    (v:ι→Form (2*n+2*n) a) (hv:Orthonormal ℂ (fun i=>gradeEmbed (v i)))
    (hprev:∀ y:PlaneFock n,V3TestClass p q (wickJ p) (wickM p) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ∀ k≤L,∀ w:Form (2*n+2*n) k,‖wickFock b (gradeEmbed w) y‖≤wickT B (wickJ p) k*‖gradeEmbed w‖)
    (g:ι→ℝ) (lam:ℝ) (hl:0≤lam) (hg:∀ i,0≤g i) (hsum:∑ i,g i=1) (hgLam:∀ i,g i≤lam) :
    (∑ i,g i*‖wickFock b (gradeEmbed (v i)) ξ‖^2)≤
      8*Real.exp 1*(lam+1/(wickM p:ℝ))*(wickT B (wickJ p) a)^2 := by
  let J:=wickJ p
  let m:=wickM p
  let hJ:1≤J:=(wickStableNumeric hp hlarge).1
  let data:=wickPhysicalData J ha haJ v hv
  let marked:=wickPhysicalPairData J ha haJ v hv
  let A:=fun i=>wickPrecedingData_op b B hB hJ (data i)
  have hm:0<m:=by have hh:32≤m:=(wickMarked_m_range hp hlarge).1; omega
  have hβ:0<wickFamilyBeta m lam:=wickFamilyBeta_pos hm hl
  have hword (W:List (WickPrecedingData (2*n) J L)) (hW:W.length≤2*m) :
      ‖Inner.inner ℂ ξ (((W.map (wickPrecedingData_op b B hB hJ)).prod) ξ)‖≤1 := by
    rw [wickPrecedingData_word_prod]
    apply (norm_inner_le_norm _ _).trans
    rw [hξ.1,one_mul]
    apply v3Physical_word_bound b B α S μ w₀ hp hpq hlarge hj hjJ hBq hb hb' hd hα hα' hr ξ hξ
    · rw [List.length_map]; omega
    · intro u hu
      obtain ⟨w,_,rfl⟩:=List.mem_map.mp hu
      exact v3Preceding_normalized B hB hJ _ _ _
    · intro u hu y hy
      obtain ⟨w,_,rfl⟩:=List.mem_map.mp hu
      exact wickPrecedingData_contract b B hB hJ w y (hprev y hy)
  have hEven (i:ι) (dir:Bool) : Even (marked i dir).degree:=by cases dir <;> exact he
  have hsort:=v3Physical_sorted_expectation b B α S μ w₀ hp hpq hlarge hj hjJ hb hb' hd hα hα' hr hB hBq ha haJ ξ hξ v hv hprev g lam hl hg hsum hgLam
  have hInd:=wickDataMarked_induction hp hlarge b B hB (by
      have h:(p:ℝ)≤q:=by exact_mod_cast hpq
      linarith) hb hb' ξ marked hEven g hg hsum lam hl hword
    (fun κ _ _ F fixed W _ hW hs hsm=>hsort κ F fixed W hW hs hsm)
  have hh:=hInd (Fin m) Empty Empty.elim (wickPairTokenWord m) (wickPairTokenWord_valid m)
       (by rw [wickPairTokenWord_length]) (by simp [m])
  have heval:wickDataWordEval b B hB hJ ξ (Empty.elim:Empty→WickPrecedingData (2*n) J L) marked (wickPairTokenWord m)=
      fun f=>Inner.inner ℂ ξ (((wickPairTokenWord m).map (wickTokenEval Empty.elim (wickPairOperator A) f)).prod ξ) := by
    funext f
    unfold wickDataWordEval
    congr 3
    apply List.map_congr_left
    intro t _
    cases t with
    | inl i=>exact i.elim
    | inr p=>exact congrFun (congrFun (wickPhysicalPairData_op b B hB hJ ha haJ v hv) (f p.1)) p.2
  rw [heval,←wickPositiveFamily_power_expect] at hh
  have hpow:(Inner.inner ℂ ξ (((wickPositiveFamily g A)^m) ξ)).re≤(2:ℝ)^m*(wickFamilyBeta m lam)^m:=
    (Complex.re_le_norm _).trans (by simpa [wickMarkedBudget] using hh)
  have hnorm:=wickPositiveFamily_jensen_bound g hg A ξ hξ.1 hm _ hβ.le hpow
  have hT:0<wickT B J a:=by linarith [wickT_ge_one hB hJ haJ]
  have hscale (i:ι):‖wickFock b (gradeEmbed (v i)) ξ‖=wickT B J a*‖A i ξ‖:=by
    unfold A data wickPhysicalData wickPrecedingData_op wickPrecedingData_letter
    rw [wickPrecedingLetter_apply,LinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hT.le]
    rw [←mul_assoc,mul_inv_cancel₀ hT.ne',one_mul]
  simp_rw [hscale,mul_pow]
  calc
    _ = (∑ i,g i*‖A i ξ‖^2)*(wickT B J a)^2:=by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    _ ≤ _:=by unfold wickFamilyBeta at hnorm; nlinarith [mul_le_mul_of_nonneg_right hnorm (sq_nonneg (wickT B J a))]


end
end YangEvenCuts
