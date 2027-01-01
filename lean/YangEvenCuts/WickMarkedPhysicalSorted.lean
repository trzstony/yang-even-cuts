import YangEvenCuts.WickSortedTargetAverage
import YangEvenCuts.WickSortedPhysical
import YangEvenCuts.WickMarkedActualInduction

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {n a L:ℕ}

noncomputable def wickPhysicalData (J:ℕ) (ha:a≤L) (haJ:a≤2*J)
    (v:ι→Form (2*n+2*n) a) (hv:Orthonormal ℂ (fun i=>gradeEmbed (v i))) (i:ι) :
    WickPrecedingData (2*n) J L :=
  ⟨a,ha,haJ,v i,wickOrthonormal_member_norm v hv i⟩

noncomputable def wickPhysicalPairData (J:ℕ) (ha:a≤L) (haJ:a≤2*J)
    (v:ι→Form (2*n+2*n) a) (hv:Orthonormal ℂ (fun i=>gradeEmbed (v i))) (i:ι) (dir:Bool) :
    WickPrecedingData (2*n) J L :=
  if dir then wickPhysicalData J ha haJ v hv i else wickPrecedingData_sharp (wickPhysicalData J ha haJ v hv i)

theorem wickPhysicalPairData_op {J:ℕ} (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤L) (haJ:a≤2*J) (v:ι→Form (2*n+2*n) a) (hv:Orthonormal ℂ (fun i=>gradeEmbed (v i))) :
    (fun i dir=>wickPrecedingData_op b B hB hJ (wickPhysicalPairData J ha haJ v hv i dir))=
      wickPairOperator (fun i=>wickPrecedingData_op b B hB hJ (wickPhysicalData J ha haJ v hv i)) := by
  funext i dir
  cases dir <;> simp [wickPhysicalPairData,wickPairOperator,wickPrecedingData_sharp_op]

noncomputable def wickFixedDataList {F κ:Type} {J:ℕ} (fixed:F→WickPrecedingData (2*n) J L)
    (W:List (WickMarkedToken F κ)) : List (WickPrecedingData (2*n) J L) :=
  W.filterMap (fun x=>match x with | .inl i=>some (fixed i) | .inr _=>none)

theorem wickFixedDataList_length {F κ:Type} {J:ℕ} (fixed:F→WickPrecedingData (2*n) J L)
    (W:List (WickMarkedToken F κ)) : (wickFixedDataList fixed W).length≤W.length :=
  List.length_filterMap_le _ W

theorem wickFixedDataList_word {F κ:Type} {J:ℕ} (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (fixed:F→WickPrecedingData (2*n) J L) (W:List (WickMarkedToken F κ)) :
    wickFixedSubword (fun i=>wickPrecedingData_op b B hB hJ (fixed i)) W=
      wickBoundedWord b ((wickFixedDataList fixed W).map (wickPrecedingData_letter B hB hJ)) := by
  rw [←wickPrecedingData_word_prod]
  induction W with
  | nil=>rfl
  | cons x W ih=>
    unfold wickFixedSubword wickFixedDataList at ih ⊢
    cases x <;> simp [ih]

theorem wickPhysical_sorted_expectation (b B α S μ:ℝ) (w₀:Form (2*n) 2) {q j:ℕ}
    (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ q:ℝ)≤B) (ha:a≤L) (haJ:a≤2*wickJ q)
    (ξ:PlaneFock n) (hξ:WickTestClass q (wickJ q) (wickM q) j (wickPhysicalTests b α S μ w₀) ξ)
    (v:ι→Form (2*n+2*n) a) (hv:Orthonormal ℂ (fun i=>gradeEmbed (v i)))
    (hprev:∀ y:PlaneFock n,WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ∀ k≤L,∀ w:Form (2*n+2*n) k,‖wickFock b (gradeEmbed w) y‖≤wickT B (wickJ q) k*‖gradeEmbed w‖)
    (g:ι→ℝ) (lam:ℝ) (hl:0≤lam) (hg:∀ i,0≤g i) (hsum:∑ i,g i=1) (hgLam:∀ i,g i≤lam)
    (κ:Type) [Fintype κ] [DecidableEq κ] (F:Type)
    (fixed:F→WickPrecedingData (2*n) (wickJ q) L) (W:List (WickMarkedToken F κ))
    (hW:W.length≤2*wickM q) (hs:0<Fintype.card κ) (hsm:Fintype.card κ≤wickM q) :
    let s:=Fintype.card κ
    ‖((s.factorial:ℂ)⁻¹)^2*(∑ e:Equiv.Perm (Fin s),∑ e':Equiv.Perm (Fin s),
      wickIndependentExpect g (wickDataWordEval b B hB (wickStableNumeric hq hlarge).1 ξ fixed
        (wickPhysicalPairData (wickJ q) ha haJ v hv) (wickSortedTarget W e e')))‖≤
        (Real.exp 1*(lam+1/(s:ℝ)))^s+wickDelta q := by
  dsimp only
  let s:=Fintype.card κ
  let J:=wickJ q
  let hJ:1≤J:=(wickStableNumeric hq hlarge).1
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
       (Real.exp 1*(lam+1/(s:ℝ)))^s+wickDelta q
  simp_rw [heval]
  rw [wickSortedTarget_average,wickFixedDataList_word]
  have hlen:E.length+s≤3*wickM q:=by
    unfold E
    rw [List.length_map]
    have hh:=wickFixedDataList_length fixed W
    omega
  have hu:∀ i y,WickTestClass q J (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ‖wickFock b (gradeEmbed (wickPrecedingData_letter B hB hJ (D i)).coeff) y‖≤1:=by
    intro i y hy
    exact wickPrecedingData_contract b B hB hJ _ y (hprev y hy)
  have hE:∀ l∈E,∀ y,WickTestClass q J (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ‖wickFock b (gradeEmbed l.coeff) y‖≤1:=by
    intro l hmem y hy
    obtain ⟨z,_,rfl⟩:=List.mem_map.mp hmem
    exact wickPrecedingData_contract b B hB hJ _ y (hprev y hy)
  have hp (f:Fin s→ι):‖wickSymmetricVector (wickSampleWord A ξ) f‖≤1 ∧
      ‖wickBoundedWord b E (wickSymmetricVector (wickSampleWord A ξ) f)‖≤
        max ‖wickSymmetricVector (wickSampleWord A ξ) f‖ (wickDelta q):=
    wickPhysical_sorted_vector b α S μ w₀ hq hlarge hj hjJ hb hb' hd hα hα' hr ξ hξ
      (fun i=>wickPrecedingData_letter B hB hJ (D i)) E hlen hu hE f
  have hEbound:=wickSorted_expect_bound g hg hsum
    (wickSymmetricVector (wickSampleWord A ξ))
    (fun f=>wickBoundedWord b E (wickSymmetricVector (wickSampleWord A ξ) f)) (wickDelta q)
    (Real.exp_nonneg _) (fun f=>(hp f).1) (fun f=>(hp f).2)
  have hmoment:=wickPhysical_symmetric_moment b B α S μ w₀ hq hlarge hj hjJ hb hb' hd hα hα' hr hB haJ ξ hξ v hv
    (fun y hy=>hprev y hy a ha) (s:=s) (by omega) hs g lam hl hg hsum hgLam
  exact hEbound.trans (add_le_add_left hmoment _)

end
end YangEvenCuts
