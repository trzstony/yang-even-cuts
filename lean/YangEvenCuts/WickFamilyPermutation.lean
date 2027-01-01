import YangEvenCuts.WickFamilyMoments
import Mathlib.GroupTheory.Perm.DomMulAct

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem wickMultiplicity_indicator {s:ℕ} (f:Fin s→ι) (i:ι) :
    wickMultiplicity f i=∑ k:Fin s,if f k=i then 1 else 0 := by
  induction s with
  | zero => simp [wickMultiplicity]
  | succ s ih =>
    have he:f=Fin.cons (f 0) (fun k:Fin s=>f k.succ):=by
      funext k
      refine Fin.cases ?_ (fun j=>?_) k <;> simp
    conv_lhs=>rw [he,wickMultiplicity_cons]
    rw [Fin.sum_univ_succ,ih]
    by_cases h:i=f 0
    · simp [h,add_comm]
    · simp [h,Ne.symm h,add_comm]

theorem wickMultiplicity_fiber_card {s:ℕ} (f:Fin s→ι) (i:ι) :
    wickMultiplicity f i=Fintype.card {k:Fin s // f k=i} := by
  rw [Fintype.card_subtype,Finset.card_filter,wickMultiplicity_indicator]

theorem wickMultiplicity_perm {s:ℕ} (f:Fin s→ι) (e:Equiv.Perm (Fin s)) (i:ι) :
    wickMultiplicity (f∘e) i=wickMultiplicity f i := by
  rw [wickMultiplicity_indicator,wickMultiplicity_indicator]
  exact Fintype.sum_equiv e _ _ (fun k=>rfl)

theorem wickMatching_perm_iff {s:ℕ} (f g:Fin s→ι) :
    (∃ e:Equiv.Perm (Fin s),f∘e=g) ↔ ∀ i,wickMultiplicity f i=wickMultiplicity g i := by
  constructor
  · rintro ⟨e,rfl⟩ i
    exact (wickMultiplicity_perm f e i).symm
  · intro h
    let E (i:ι) : {k:Fin s // g k=i} ≃ {k:Fin s // f k=i} :=
      Fintype.equivOfCardEq (by rw [←wickMultiplicity_fiber_card,←wickMultiplicity_fiber_card,h])
    refine ⟨Equiv.ofFiberEquiv E,?_⟩
    funext k
    exact Equiv.ofFiberEquiv_map E k

noncomputable def wickMatchEquiv {s:ℕ} (f g:Fin s→ι) (e:Equiv.Perm (Fin s))
    (he:f∘e=g) :
    {p:Equiv.Perm (Fin s) // f∘p=g} ≃ {p:Equiv.Perm (Fin s) // f∘p=f} where
  toFun p:=⟨e.symm.trans p.val,by
    funext k
    have hh:=congrFun p.property (e.symm k)
    have hh' :=congrFun he (e.symm k)
    simp only [Function.comp_apply,Equiv.trans_apply] at hh hh' ⊢
    rw [hh,←hh',Equiv.apply_symm_apply]⟩
  invFun p:=⟨e.trans p.val,by
    funext k
    have hh:=congrFun p.property (e k)
    have hh' :=congrFun he k
    simp only [Function.comp_apply,Equiv.trans_apply] at hh hh' ⊢
    rw [hh,hh']⟩
  left_inv p:=by ext k; simp
  right_inv p:=by ext k; simp

theorem wickMatching_perm_card {s:ℕ} (f g:Fin s→ι) :
    Fintype.card {e:Equiv.Perm (Fin s) // f∘e=g}=
      if ∀ i,wickMultiplicity f i=wickMultiplicity g i then ∏ i,(wickMultiplicity f i).factorial else 0 := by
  classical
  by_cases hm:∀ i,wickMultiplicity f i=wickMultiplicity g i
  · obtain ⟨e,he⟩:=(wickMatching_perm_iff f g).mpr hm
    rw [if_pos hm,Fintype.card_congr (wickMatchEquiv f g e he),DomMulAct.stabilizer_card]
    simp_rw [←wickMultiplicity_fiber_card]
  · rw [if_neg hm,Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨e,he⟩=>hm ((wickMatching_perm_iff f g).mp ⟨e,he⟩)⟩

end
end YangEvenCuts
