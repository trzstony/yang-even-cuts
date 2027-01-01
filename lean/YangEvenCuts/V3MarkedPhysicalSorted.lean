import YangEvenCuts.V3SortedPhysical
import YangEvenCuts.V3FamilySymmetricPhysical
import YangEvenCuts.WickMarkedPhysicalSorted

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {n a L:ℕ}
set_option maxHeartbeats 1000000
theorem v3Physical_sorted_expectation (b B α S μ:ℝ) (w₀:Form (2*n) 2) {p q j:ℕ}
    (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ p)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n:ℕ):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ p:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (ha:a≤L) (haJ:a≤2*wickJ p)
    (ξ:PlaneFock n) (hξ:V3TestClass p q (wickJ p) (wickM p) j (wickPhysicalTests b α S μ w₀) ξ)
    (v:ι→Form (2*n+2*n) a) (hv:Orthonormal ℂ (fun i=>gradeEmbed (v i)))
    (hprev:∀ y:PlaneFock n,V3TestClass p q (wickJ p) (wickM p) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ∀ k≤L,∀ w:Form (2*n+2*n) k,‖wickFock b (gradeEmbed w) y‖≤wickT B (wickJ p) k*‖gradeEmbed w‖)
    (g:ι→ℝ) (lam:ℝ) (hl:0≤lam) (hg:∀ i,0≤g i) (hsum:∑ i,g i=1) (hgLam:∀ i,g i≤lam)
    (κ:Type) [Fintype κ] [DecidableEq κ] (F:Type)
    (fixed:F→WickPrecedingData (2*n) (wickJ p) L) (W:List (WickMarkedToken F κ))
    (hW:W.length≤2*wickM p) (hs:0<Fintype.card κ) (hsm:Fintype.card κ≤wickM p) :
    let s:=Fintype.card κ
    ‖((s.factorial:ℂ)⁻¹)^2*(∑ e:Equiv.Perm (Fin s),∑ e':Equiv.Perm (Fin s),
      wickIndependentExpect g (wickDataWordEval b B hB (wickStableNumeric hp hlarge).1 ξ fixed
        (wickPhysicalPairData (wickJ p) ha haJ v hv) (wickSortedTarget W e e')))‖≤
        (Real.exp 1*(lam+1/(s:ℝ)))^s+wickDelta p := by
  dsimp only
  let s:=Fintype.card κ
  let J:=wickJ p
  let hJ:1≤J:=(wickStableNumeric hp hlarge).1
  let D:=wickPhysicalData J ha haJ v hv
  let op:=wickPrecedingData_op b B hB hJ (d:=2*n) (L:=L)
  let A:=fun i=>op (D i)
  let E:=(wickFixedDataList fixed W).map (wickPrecedingData_letter B hB hJ)
  have heval (U:List (WickMarkedToken F κ)) :
    wickDataWordEval b B hB hJ ξ fixed (wickPhysicalPairData J ha haJ v hv) U=
      fun f=>Inner.inner ℂ ξ (((U.map (wickTokenEval (fun i=>op (fixed i)) (wickPairOperator A) f)).prod) ξ) := by
    funext f
    unfold wickDataWordEval
    congr 3
    apply List.map_congr_left
    intro t _
    cases t with
    | inl i=>rfl
    | inr i=>exact congrFun (congrFun (wickPhysicalPairData_op b B hB hJ ha haJ v hv) (f i.1)) i.2
  change ‖((s.factorial:ℂ)⁻¹)^2*(∑ e:Equiv.Perm (Fin s),∑ e':Equiv.Perm (Fin s),
    wickIndependentExpect g (wickDataWordEval b B hB hJ ξ fixed (wickPhysicalPairData J ha haJ v hv) (wickSortedTarget W e e')))‖≤
       (Real.exp 1*(lam+1/(s:ℝ)))^s+wickDelta p
  simp_rw [heval]
  rw [wickSortedTarget_average,wickFixedDataList_word]
  have hlen:E.length+s≤3*wickM p:=by
    unfold E
    rw [List.length_map]
    have hh:=wickFixedDataList_length fixed W
    omega
  have hu:∀ i y,V3TestClass p q J (wickM p) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ‖wickFock b (gradeEmbed (wickPrecedingData_letter B hB hJ (D i)).coeff) y‖≤1:=by
    intro i y hy
    exact wickPrecedingData_contract b B hB hJ _ y (hprev y hy)
  have hE:∀ l∈E,∀ y,V3TestClass p q J (wickM p) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ‖wickFock b (gradeEmbed l.coeff) y‖≤1:=by
    intro l hmem y hy
    obtain ⟨z,_,rfl⟩:=List.mem_map.mp hmem
    exact wickPrecedingData_contract b B hB hJ _ y (hprev y hy)
  have hsorted (f:Fin s→ι):‖wickSymmetricVector (wickSampleWord A ξ) f‖≤1 ∧
      ‖wickBoundedWord b E (wickSymmetricVector (wickSampleWord A ξ) f)‖≤
        max ‖wickSymmetricVector (wickSampleWord A ξ) f‖ (wickDelta p):=
    v3Physical_sorted_vector b B α S μ w₀ hp hpq hlarge hj hjJ hBq hb hb' hd hα hα' hr ξ hξ
      (fun i=>wickPrecedingData_letter B hB hJ (D i)) E hlen (fun i=>v3Preceding_normalized B hB hJ _ _ _) (by intro u hu; obtain ⟨z,_,rfl⟩:=List.mem_map.mp hu; exact v3Preceding_normalized B hB hJ _ _ _) hu hE f
  have hEbound:=wickSorted_expect_bound g hg hsum
    (wickSymmetricVector (wickSampleWord A ξ))
    (fun f=>wickBoundedWord b E (wickSymmetricVector (wickSampleWord A ξ) f)) (wickDelta p)
    (Real.exp_nonneg _) (fun f=>(hsorted f).1) (fun f=>(hsorted f).2)
  have hmoment:=v3Physical_symmetric_moment b B α S μ w₀ hp hpq hlarge hj hjJ hb hb' hd hα hα' hr hB hBq haJ ξ hξ v hv
    (fun y hy=>hprev y hy a ha) (s:=s) (by omega) hs g lam hl hg hsum hgLam
  exact hEbound.trans (add_le_add_left hmoment _)


end
end YangEvenCuts
