import YangEvenCuts.WickOmega
import YangEvenCuts.PhysicalAnnMass

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

def omegaPairIndex (i:Fin d) : DetIndex (d+d) 2 :=
  ⟨{Fin.castAdd d i,Fin.natAdd d i},by rw [Finset.card_pair (castAdd_ne_natAdd i i)]⟩

theorem omegaPairIndex_injective : Function.Injective (omegaPairIndex (d:=d)) := by
  intro i j h
  have hh:=congrArg Subtype.val h
  have hi:Fin.castAdd d i∈(omegaPairIndex j).val:=by rw [←hh]; simp [omegaPairIndex]
  simp only [omegaPairIndex,Finset.mem_insert,Finset.mem_singleton] at hi
  exact hi.elim (fun e=>Fin.ext (congrArg (fun t:Fin (d+d)=>t.val) e))
    (fun e=>(castAdd_ne_natAdd i j e).elim)

theorem omegaPairIndex_sort (i:Fin d) :
    (omegaPairIndex i).val.sort=[Fin.castAdd d i,Fin.natAdd d i] := by
  change ({Fin.castAdd d i,Fin.natAdd d i}:Finset (Fin (d+d))).sort=_
  rw [Finset.sort_insert]
  · simp
  · intro a ha
    have e:a=Fin.natAdd d i:=by simpa using ha
    subst a
    change i.val≤d+i.val
    omega
  · exact Finset.notMem_singleton.mpr (castAdd_ne_natAdd i i)

theorem omegaPair_eq_ann (i:Fin d) :
    wickOmegaPair i=physicalOrderedAnn (omegaPairIndex i).val.sort := by
  rw [omegaPairIndex_sort]
  simp [wickOmegaPair,physicalOrderedAnn]

end
end YangEvenCuts
