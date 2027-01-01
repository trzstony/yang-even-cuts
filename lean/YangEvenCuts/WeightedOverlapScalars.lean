import YangEvenCuts.ExchangeContractionSquare
import YangEvenCuts.TwoCopyGlobalFactor

namespace YangEvenCuts

noncomputable def weightedA (u v:ℝ) := Real.sqrt (dilationG u/dilationH v)
noncomputable def weightedB (u v:ℝ) := Real.sqrt ((u+v)/dilationH v)

theorem weightedA_rootB (u v:ℝ) (hu:0<u) (hv:0<v) :
    (dilationG u)⁻¹*(Real.sqrt (u+v)*weightedA u v)=
      exchangeRootB (fun _ : Unit=>dilationXi u v) () := by
  have hg:=dilationG_pos u
  have hh:=dilationH_pos v
  have ht:0<u+v:=by positivity
  have hA : weightedA u v^2=dilationG u/dilationH v := Real.sq_sqrt (by positivity)
  have hB := exchangeRootB_sq (fun _ : Unit=>dilationXi u v) ()
  have he : ((dilationG u)⁻¹*(Real.sqrt (u+v)*weightedA u v))^2=
      (exchangeRootB (fun _ : Unit=>dilationXi u v) ())^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt ht.le,hA,hB]
    unfold exchangeB
    change _ = (Real.sqrt (1+(dilationXi u v)^2))⁻¹
    rw [← dilationXi_weight u v hu hv]
    field_simp <;> ring
  apply le_antisymm
  · apply le_of_sq_le_sq he.le
    unfold exchangeRootB
    positivity
  · apply le_of_sq_le_sq he.ge
    unfold weightedA
    positivity

theorem weightedB_rootB (u v:ℝ) (hu:0<u) (hv:0<v) :
    (Real.sqrt (u+v))⁻¹*weightedB u v=
      exchangeRootB (fun _ : Unit=> -v) () := by
  have hh:=dilationH_pos v
  have ht:0<u+v:=by positivity
  have hB : weightedB u v^2=(u+v)/dilationH v := Real.sq_sqrt (by positivity)
  have hb := exchangeRootB_sq (fun _ : Unit=> -v) ()
  have he : ((Real.sqrt (u+v))⁻¹*weightedB u v)^2=
      (exchangeRootB (fun _ : Unit=> -v) ())^2 := by
    rw [mul_pow,inv_pow,Real.sq_sqrt ht.le,hB,hb]
    unfold exchangeB dilationG dilationH
    rw [neg_pow_two]
    field_simp <;> ring
  apply le_antisymm
  · apply le_of_sq_le_sq he.le
    unfold exchangeRootB; positivity
  · apply le_of_sq_le_sq he.ge
    unfold weightedB; positivity

theorem exchangeRootB_neg {ι:Type*} (w:ι→ℝ) :
    exchangeRootB (fun i=> -w i)=exchangeRootB w := by
  funext i
  unfold exchangeRootB exchangeB dilationG
  rw [neg_pow_two]

section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

theorem copyContraction_add (u v:ι→ℝ) :
    copyContraction (fun i=>u i+v i)=copyContraction u+copyContraction v := by
  unfold copyContraction
  simp only [Complex.ofReal_add,add_smul,Finset.sum_add_distrib]

theorem copyContraction_exp_add (u v:ι→ℝ) :
    IsNilpotent.exp (copyContraction (fun i=>u i+v i))=
      IsNilpotent.exp (copyContraction u)*IsNilpotent.exp (copyContraction v) := by
  rw [copyContraction_add,IsNilpotent.exp_add_of_commute (copyContraction_comm u v)
    (copyContraction_nilpotent u) (copyContraction_nilpotent v)]

end
end YangEvenCuts
