import YangEvenCuts.PrimitiveBinomialMoments

namespace YangEvenCuts
open scoped BigOperators

theorem primitiveBinomial_adjacent (n j:ℕ) (hj:j<n) (t:ℝ) :
    primitiveBinomialMass n t (j+1)*((j:ℝ)+1)*(1-t)=
      primitiveBinomialMass n t j*((n:ℝ)-(j:ℝ))*t := by
  have he:=congrArg (fun k:ℕ=>(k:ℝ)) (Nat.choose_succ_right_eq n j)
  push_cast [Nat.cast_sub hj.le] at he
  unfold primitiveBinomialMass
  rw [show n-j=(n-(j+1))+1 by omega,pow_succ',pow_succ']
  calc
    _ = ((n.choose (j+1):ℝ)*((j:ℝ)+1))*t*t^j*(1-t)^(n-(j+1))*(1-t):=by ring
    _ = _:=by rw [he]; ring

theorem primitiveBinomial_increasing (n j:ℕ) (hj:j<n) (t:ℝ) (ht:0<t) (ht1:t<1)
    (he:(j:ℝ)+1≤((n:ℝ)+1)*t) :
    primitiveBinomialMass n t j≤primitiveBinomialMass n t (j+1) := by
  have hpos:0<((j:ℝ)+1)*(1-t):=by positivity
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ primitiveBinomialMass n t j*(((n:ℝ)-(j:ℝ))*t):=by
      apply mul_le_mul_of_nonneg_left _ (primitiveBinomialMass_nonneg _ _ ht.le ht1.le _)
      nlinarith
    _ = _:=by simpa only [mul_assoc] using (primitiveBinomial_adjacent n j hj t).symm

theorem primitiveBinomial_decreasing (n j:ℕ) (hj:j<n) (t:ℝ) (ht:0<t) (ht1:t<1)
    (he:((n:ℝ)+1)*t≤(j:ℝ)+1) :
    primitiveBinomialMass n t (j+1)≤primitiveBinomialMass n t j := by
  have hpos:0<((j:ℝ)+1)*(1-t):=by positivity
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = primitiveBinomialMass n t j*(((n:ℝ)-(j:ℝ))*t):=by simpa only [mul_assoc] using primitiveBinomial_adjacent n j hj t
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_left _ (primitiveBinomialMass_nonneg _ _ ht.le ht1.le _)
      nlinarith

theorem primitiveBinomial_mode (n i:ℕ) (hi:i≤n) (t:ℝ) (ht:0<t) (ht1:t<1)
    (hl:(i:ℝ)≤((n:ℝ)+1)*t) (hu:((n:ℝ)+1)*t≤(i:ℝ)+1) :
    ∀ j ≤ n,primitiveBinomialMass n t j≤primitiveBinomialMass n t i := by
  intro j hj
  rcases le_or_gt j i with hji|hij
  · have hh:∀ k ≤ i,primitiveBinomialMass n t (i-k)≤primitiveBinomialMass n t i:=by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hlt:i-(k+1)<n:=by omega
        have hinc:=primitiveBinomial_increasing n (i-(k+1)) hlt t ht ht1 (by
          have h:((i-(k+1):ℕ):ℝ)+1≤(i:ℝ):=by
            have hh:i-(k+1)+1 ≤ i :=by omega
            exact_mod_cast hh
          exact h.trans hl)
        rw [show i-(k+1)+1=i-k by omega] at hinc
        exact hinc.trans (ih (by omega))
    simpa only [Nat.sub_sub_self hji] using hh (i-j) (by omega)
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hij.le
    clear hij
    induction k with
    | zero => simp
    | succ k ih =>
      have hd:=primitiveBinomial_decreasing n (i+k) (by omega) t ht ht1 (by
        have h:(i:ℝ)+1≤((i+k:ℕ):ℝ)+1:=by push_cast; linarith [show 0≤(k:ℝ) by positivity]
        exact hu.trans h)
      exact hd.trans (ih (by omega))

end YangEvenCuts
