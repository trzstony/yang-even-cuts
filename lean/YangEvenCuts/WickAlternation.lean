import YangEvenCuts.WickHeadAlternation

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickListContract_swap (b:ℝ) (t a c:WickLabel d) (F:List (WickLabel d)→WickOp d)
    (P L:List (WickLabel d))
    (hswap:∀ P' L':List (WickLabel d),P'.length+L'.length<P.length+L.length →
       F (P'++a::c::L')= -F (P'++c::a::L')) :
    wickListContract b t F (P++a::c::L)= -wickListContract b t F (P++c::a::L) := by
  induction P generalizing F with
  | nil =>
    simp only [List.nil_append]
    rw [wickListContract_cons,wickListContract_cons,wickListContract_cons,wickListContract_cons]
    have he:wickListContract b t (fun R=>F (a::c::R)) L=
        -wickListContract b t (fun R=>F (c::a::R)) L:=by
      rw [← wickListContract_neg]
      apply wickListContract_congr
      intro j
      have hlen: ([]:List (WickLabel d)).length+(L.eraseIdx j.val).length<
        ([]:List (WickLabel d)).length+L.length:=by
        rw [List.length_eraseIdx_of_lt j.isLt]
        have hj:=j.isLt
        simp
        omega
      exact hswap [] (L.eraseIdx j.val) hlen
    rw [he]
    abel
  | cons e P ih =>
    simp only [List.cons_append]
    rw [wickListContract_cons,wickListContract_cons]
    have he:=hswap P L (by simp)
    have hc:=ih (fun R=>F (e::R)) (fun P' L' hlt=>by
      have hh:=hswap (e::P') L' (by simp only [List.length_cons] at *; omega)
      exact hh)
    rw [he,hc,smul_neg]
    abel

theorem wickWord_swap (b:ℝ) (a c:WickLabel d) (P L:List (WickLabel d)) :
    wickWord b (P++a::c::L)= -wickWord b (P++c::a::L) := by
  -- Strong induction on total context length; every deletion shortens it.
  let N:=P.length+L.length
  have h:∀ n:ℕ,∀ P L:List (WickLabel d),P.length+L.length=n →
      wickWord b (P++a::c::L)= -wickWord b (P++c::a::L):=by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro P L hn
      cases P with
      | nil => exact wickWord_head_swap b a c L
      | cons e P =>
        simp only [List.cons_append]
        rw [wickWord_cons_contract,wickWord_cons_contract]
        have he:=ih (P.length+L.length) (by simp only [List.length_cons] at hn; omega) P L rfl
        have hc:=wickListContract_swap b e a c (wickWord b) P L (fun P' L' hlt=>
          ih (P'.length+L'.length) (by simp only [List.length_cons] at hn; omega) P' L' rfl)
        rw [he,hc,mul_neg]
        abel
  exact h N P L rfl

theorem wickWord_adjacent_repeat (b:ℝ) (a:WickLabel d) (P L:List (WickLabel d)) :
    wickWord b (P++a::a::L)=0 := by
  have h:=wickWord_swap b a a P L
  have hh:(2:ℂ) • wickWord b (P++a::a::L)=0:=by
    rw [two_smul]
    calc
      _ = -wickWord b (P++a::a::L)+wickWord b (P++a::a::L):=congrArg (fun t=>t+wickWord b (P++a::a::L)) h
      _ = 0:=neg_add_cancel _
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

end
end YangEvenCuts
