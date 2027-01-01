import YangEvenCuts.TransportFourierCost
namespace YangEvenCuts

theorem transportCost_character (S:Set (ℝ × ℝ)) (u:ℝ × ℝ):
    TransportFourierCost S (transportCharacter u) 1:=by
  refine ⟨by norm_num,?_⟩
  intro ι _ C v hv ρ hρ hc
  rw [mul_one]
  exact hc u

theorem transportCost_one (S:Set (ℝ × ℝ)):
    TransportFourierCost S (fun _=>1) 1:=by
  apply transportCost_congr (transportCost_character S 0)
  intro p _
  simp [transportCharacter]

theorem transportCost_pow {S:Set (ℝ × ℝ)} {f:ℝ × ℝ→ℂ} {M:ℝ}
    (hf:TransportFourierCost S f M) (k:ℕ):
    TransportFourierCost S (fun p=>f p^k) (M^k):=by
  induction k with
  | zero => simpa using transportCost_one S
  | succ k ih =>
    have hh:=transportCost_product ih hf
    simpa only [pow_succ] using hh

theorem transportCost_sub {S:Set (ℝ × ℝ)} {f g:ℝ × ℝ→ℂ} {M N:ℝ}
    (hf:TransportFourierCost S f M) (hg:TransportFourierCost S g N):
    TransportFourierCost S (fun p=>f p-g p) (M+N):=by
  have hh:=transportCost_scale hg (-1:ℂ)
  norm_num at hh
  apply transportCost_congr (transportCost_add hf hh)
  intro p _
  ring

end YangEvenCuts
