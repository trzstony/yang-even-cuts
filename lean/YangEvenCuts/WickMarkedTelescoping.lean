import YangEvenCuts.WickMarkedSorting
import YangEvenCuts.WickIndependentExpectation

namespace YangEvenCuts
section
variable {X:Type*}

theorem wickMarkedMove_perm {fixed:X→Bool} {L M:List X} (h:WickMarkedMove fixed L M) :
    L.Perm M := by
  cases h with
  | adj P Q a b h => exact (List.Perm.swap _ _ _).append_left P

theorem wickMarkedMove_filter {fixed:X→Bool} {L M:List X} (h:WickMarkedMove fixed L M) :
    L.filter fixed=M.filter fixed := by
  cases h with
  | adj P Q a b h =>
    rcases h with h|h <;> simp [List.filter_append,List.filter_cons,h]

theorem wickMarkedPath_perm {fixed:X→Bool} {k:ℕ} {L M:List X} (h:WickMarkedPath fixed k L M) :
    L.Perm M := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons h _ ih => exact (wickMarkedMove_perm h).trans ih

theorem wickMarkedPath_telescope {fixed:X→Bool} {k:ℕ} {L M:List X}
    (path:WickMarkedPath fixed k L M) (F:List X→ℂ) (C:ℝ) (hC:0≤C)
    (hlocal:∀ U V:List X,L.Perm U→WickMarkedMove fixed U V→‖F U-F V‖≤C) :
    ‖F L-F M‖≤(k:ℝ)*C := by
  induction path with
  | nil => simp
  | @cons k L M N h rest ih =>
    have hp:=wickMarkedMove_perm h
    have hloc:=hlocal L M (List.Perm.refl _) h
    have hrest:=ih (fun U V hU hUV=>hlocal U V (hp.trans hU) hUV)
    rw [show F L-F N=(F L-F M)+(F M-F N) by ring]
    calc
      _ ≤ ‖F L-F M‖+‖F M-F N‖:=norm_add_le _ _
      _ ≤ C+(k:ℝ)*C:=add_le_add hloc hrest
      _ = _:=by push_cast; ring

theorem wickMarked_sort_telescope (fixed:X→Bool) (L T:List X)
    (hn:L.Nodup) (hp:L.Perm T) (hf:L.filter fixed=T.filter fixed)
    (F:List X→ℂ) (C:ℝ) (hC:0≤C)
    (hlocal:∀ U V:List X,L.Perm U→WickMarkedMove fixed U V→‖F U-F V‖≤C) :
    ‖F L-F T‖≤(L.length:ℝ)^2*C := by
  obtain ⟨k,hk,h⟩:=wickMarked_sort fixed L T hn hp hf
  have hh:=wickMarkedPath_telescope h F C hC hlocal
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hC)

end
end YangEvenCuts
