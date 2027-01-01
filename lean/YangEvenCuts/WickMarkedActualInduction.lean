import YangEvenCuts.WickMarkedLocalSwap
import YangEvenCuts.WickMarkedTarget
import YangEvenCuts.WickMarkedInductionStep

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {d L:ℕ}

/-- Strong induction on the number of distinct sample positions.  The
sorted expectation hypothesis is precisely the already separated
symmetrized-word estimate plus continuation estimate. -/
theorem wickDataMarked_induction {q:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B:ℝ) (hB:(wickJ q:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1)
    (ξ:Reused.Fk (Fin d)) (marked:ι→Bool→WickPrecedingData d (wickJ q) L)
    (heven:∀ i dir,Even (marked i dir).degree)
    (g:ι→ℝ) (hg:∀ i,0≤g i) (hsum:∑ i,g i=1) (lam:ℝ) (hl:0≤lam)
    (hword:∀ W:List (WickPrecedingData d (wickJ q) L),W.length≤2*wickM q→
      ‖Inner.inner ℂ ξ (((W.map (wickPrecedingData_op b B hB (wickStableNumeric hq hlarge).1)).prod) ξ)‖≤1)
    (hsorted:∀ (κ:Type) [Fintype κ] [DecidableEq κ] (F:Type)
      (fixed:F→WickPrecedingData d (wickJ q) L) (W:List (WickMarkedToken F κ)),
      WickTokenValid W→W.length≤2*wickM q→0<Fintype.card κ→Fintype.card κ≤wickM q→
      ‖((Fintype.card κ).factorial:ℂ)⁻¹^2*
        (∑ e:Equiv.Perm (Fin (Fintype.card κ)),∑ e':Equiv.Perm (Fin (Fintype.card κ)),
          wickIndependentExpect g (wickDataWordEval b B hB (wickStableNumeric hq hlarge).1 ξ fixed marked (wickSortedTarget W e e')))‖≤
        (Real.exp 1*(lam+1/(Fintype.card κ:ℝ)))^(Fintype.card κ)+wickDelta q) :
    ∀ (κ:Type) [Fintype κ] [DecidableEq κ] (F:Type)
      (fixed:F→WickPrecedingData d (wickJ q) L) (W:List (WickMarkedToken F κ)),
      WickTokenValid W→W.length≤2*wickM q→Fintype.card κ≤wickM q→
      ‖wickIndependentExpect g (wickDataWordEval b B hB (wickStableNumeric hq hlarge).1 ξ fixed marked W)‖≤
        wickMarkedBudget (wickM q) (wickFamilyBeta (wickM q) lam) (Fintype.card κ) := by
  classical
  let hJ:1≤wickJ q:=(wickStableNumeric hq hlarge).1
  let β:=wickFamilyBeta (wickM q) lam
  let M:=wickMarkedBudget (wickM q) β
  have hm:32≤wickM q:=(wickMarked_m_range hq hlarge).1
  have hβ:0<β:=wickFamilyBeta_pos (by omega) hl
  let P (s:ℕ) : Prop:=∀ (κ:Type) [Fintype κ] [DecidableEq κ] (F:Type)
      (fixed:F→WickPrecedingData d (wickJ q) L) (W:List (WickMarkedToken F κ)),
      WickTokenValid W→W.length≤2*wickM q→Fintype.card κ=s→s≤wickM q→
      ‖wickIndependentExpect g (wickDataWordEval b B hB hJ ξ fixed marked W)‖≤M s
  have hP:∀ s,P s:=by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro κ _ _ F fixed W hvalid hlen hcard hsm
      by_cases hzero:s=0
      · subst s
        have hh:‖wickIndependentExpect g (wickDataWordEval b B hB hJ ξ fixed marked W)‖≤1:=by
          apply wickIndependentExpect_norm_bound g hg hsum
          intro f
          have hc:=hword (W.map (wickTokenEval fixed marked f)) (by simpa using hlen)
          simpa [wickDataWordEval,List.map_map] using hc
        apply hh.trans
        unfold M wickMarkedBudget
        rw [hzero,pow_zero,mul_one]
        exact one_le_pow₀ (by norm_num)
      · have hs:0<s:=by omega
        let Fexp:=fun W:List (WickMarkedToken F κ)=>wickIndependentExpect g (wickDataWordEval b B hB hJ ξ fixed marked W)
        let η:=Equiv.Perm (Fin (Fintype.card κ))×Equiv.Perm (Fin (Fintype.card κ))
        let T:η→List (WickMarkedToken F κ):=fun x=>wickSortedTarget W x.1 x.2
        have hη:0<Fintype.card η:=Fintype.card_pos
        have hlocal:∀ U V:List (WickMarkedToken F κ),W.Perm U→WickMarkedMove wickTokenFixed U V→
            ‖Fexp U-Fexp V‖≤(q:ℝ)^(-(2/5:ℝ))*max (M (s-1)) (M (s-2)):=by
          intro U V hp hm
          cases hm with
          | adj P Q a c hmark =>
            have hv:=wickTokenValid_perm hp hvalid
            have hlen':(P++a::c::Q).length≤2*wickM q:=by rw [←hp.length_eq]; exact hlen
            apply wickDataWordEval_local hq hlarge b B hB hBq hb hb' ξ fixed marked heven g hg hsum P Q a c hmark
            · exact le_trans (wickMarkedBudget_pos _ _ hβ).le (le_max_left _ _)
            · intro x u v
              let p:=fun i:κ=>i∈wickTokenTouched a c
              let κ':= {i:κ // ¬p i}
              let F':=WickResidualFixed F κ p
              let fixed':=wickResidualFixedEval p fixed marked x u v
              let W':=wickResidualTokenWord p P Q
              have hW':WickTokenValid W':=wickResidualTokenWord_valid P Q a c hv
              have hl':W'.length≤2*wickM q:=by
                unfold W'; rw [wickResidualTokenWord_length]
                simp only [List.length_append,List.length_cons] at hlen'
                omega
              have hn':Fintype.card κ'<s:=by rw [←hcard]; exact wickTouched_complement_lt a c hmark
              have hc:=wickTouched_complement_card a c hmark
              have hbound:=ih (Fintype.card κ') hn' κ' F' fixed' W' hW' hl' rfl (by omega)
              apply hbound.trans
              change M (Fintype.card κ')≤max (M (s-1)) (M (s-2))
              rcases hc with hc|hc
              · have he:Fintype.card κ'=s-1:=by rw [←hcard]; exact hc
                rw [he]; exact le_max_left _ _
              · have he:Fintype.card κ'=s-2:=by rw [←hcard]; exact hc
                rw [he]; exact le_max_right _ _
        have hsort:‖(Fintype.card η:ℂ)⁻¹*(∑ i,Fexp (T i))‖≤
          (Real.exp 1*(lam+1/(s:ℝ)))^s+wickDelta q:=by
          have hh:=hsorted κ F fixed W hvalid hlen (by omega) (by omega)
          unfold η T Fexp
          rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.sum_prod_type]
          push_cast
          rw [mul_inv,←pow_two]
          simpa [hcard] using hh
        exact wickMarked_induction_step hq hlarge hl hs hsm wickTokenFixed W T hη hvalid.1 hlen
          (fun i=>wickSortedTarget_perm W hvalid i.1 i.2)
          (fun i=>(wickSortedTarget_filter W i.1 i.2).symm) Fexp hlocal hsort
  intro κ _ _ F fixed W hW hlW hsm
  exact hP (Fintype.card κ) κ F fixed W hW hlW rfl hsm

end
end YangEvenCuts
