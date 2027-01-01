import YangEvenCuts.SectorColorLabels
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 700000
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

noncomputable def sectorSign (e:Bool):ℂ:=if e then -1 else 1

noncomputable def sectorRoot (e:Bool):ℂ:=if e then Complex.I else 1

theorem sectorRoot_norm (e:Bool):‖sectorRoot e‖=1:=by cases e <;> simp [sectorRoot]

theorem sectorRoot_sq (e:Bool):sectorRoot e*sectorRoot e=sectorSign e:=by
  cases e <;> simp [sectorRoot,sectorSign,Complex.I_mul_I]

theorem sectorRoot_conj_mul (e:Bool):star (sectorRoot e)*sectorRoot e=1:=by
  rw [Complex.star_def,Complex.conj_mul',sectorRoot_norm]; norm_num

theorem sectorRoot_mul_conj (e:Bool):sectorRoot e*star (sectorRoot e)=1:=by rw [mul_comm,sectorRoot_conj_mul]

theorem sectorRoot_conj_sq (e:Bool):star (sectorRoot e)*star (sectorRoot e)=sectorSign e:=by
  rw [←star_mul,sectorRoot_sq]
  cases e <;> simp [sectorSign]

theorem sectorSign_average (F:Finset ι):
    (∑ e:ι→Bool,∏ i∈F,sectorSign (e i))=(if F=∅ then (Fintype.card (ι→Bool):ℂ) else 0):=by
  classical
  by_cases h:F=∅
  · simp [h]
  have H:(∑ e:ι→Bool,∏ i∈F,sectorSign (e i))=∑ e:ι→Bool,∏ i:ι,(if i∈F then sectorSign (e i) else 1):=by
    apply Finset.sum_congr rfl
    intro e he
    rw [←Finset.prod_filter]
    simp
  rw [H,←Fintype.prod_sum (fun (i:ι) (e:Bool)=>if i∈F then sectorSign e else 1)]
  -- The function-space sum factorizes into independent two-point sums.
  simp only [if_neg h]
  obtain ⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Fintype.sum_bool]
  simp [hi,sectorSign]

end YangEvenCuts
