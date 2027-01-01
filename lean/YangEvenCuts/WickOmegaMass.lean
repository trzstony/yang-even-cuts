import YangEvenCuts.WickOmegaIndex

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem sum_injective_le {ι κ:Type*} [Fintype ι] [Fintype κ] (e:ι→κ) (he:Function.Injective e)
    (f:κ→ℝ) (hf:∀ i,0≤f i) : (∑ i,f (e i))≤∑ i,f i := by
  classical
  calc
    _ = ∑ i∈Finset.univ.image e,f i := (Finset.sum_image he.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>hf i)

set_option backward.isDefEq.respectTransparency false in
theorem wickOmegaPair_mass (n:ℕ) (x:Reused.Fk (WickLabel d)) (hx:FockDegreeLE n x) :
    (∑ i:Fin d,‖wickOmegaPair i x‖^2)≤(n.choose 2:ℝ)*‖x‖^2 := by
  have hh : ∀ i:Fin d,‖wickOmegaPair i x‖^2 = ‖physicalOrderedAnn (d:=d+d) (omegaPairIndex i).val.sort x‖^2 := by
    intro i
    rw [omegaPair_eq_ann i]
  let f:DetIndex (d+d) 2→ℝ:=fun I=>‖physicalOrderedAnn (d:=d+d) I.val.sort x‖^2
  have h₁:(∑ i:Fin d,f (omegaPairIndex i))≤∑ I:DetIndex (d+d) 2,f I:=
    sum_injective_le (omegaPairIndex (d:=d)) (omegaPairIndex_injective (d:=d)) f (fun i=>sq_nonneg _)
  have h₂:(∑ I:DetIndex (d+d) 2,f I)≤(n.choose 2:ℝ)*‖x‖^2:=
    physicalAnn_band_mass (d:=d+d) 2 n x hx
  calc
    _ = ∑ i:Fin d,f (omegaPairIndex i):=Finset.sum_congr rfl (fun i _=>hh i)
    _ ≤ _ := h₁.trans h₂

end
end YangEvenCuts
