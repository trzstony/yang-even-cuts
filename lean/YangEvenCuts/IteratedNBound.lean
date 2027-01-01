import YangEvenCuts.MultiTokenBounds
import YangEvenCuts.PairSpectralBands

/-! Uniform higher commutator estimate of §4, retaining the manuscript's
constant 40.  The normal-order estimate used here is slightly stronger:
2^orders (b+2q)^letters. -/
namespace YangEvenCuts
open scoped BigOperators

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem sumTerms_bound (A : EndOp E) (l : List SignedTokenWord) (x:E) (C : ℝ) (hC:0≤C)
    (h : ∀ p ∈ l, ‖p.1‖=1 ∧ ‖tokenProduct A p.2 x‖≤C) :
    ‖sumTerms A l x‖≤(l.length:ℝ)*C := by
  induction l with
  | nil => simp [sumTerms]
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change ‖(p.1 • tokenProduct A p.2 + sumTerms A l) x‖≤_
    rw [LinearMap.add_apply,LinearMap.smul_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,hp.1,one_mul]
    have hh := add_le_add hp.2 ht
    simp only [List.length_cons,Nat.cast_succ]
    linarith

theorem iteratedN_band_bound (A : EndOp E) (j : ℝ) (hj:1≤j)
    (hIter : ∀ v : List Bool, ∀ y : E, ‖alIter A v y‖≤2^v.length*‖y‖)
    (u : Bool) (h : ℕ) (hh:1≤h) (x:E) (hx:x∈gramBand A j) :
    ‖((opComm (alN A))^[h] (alLetter A u)) x‖ ≤
      40^h*(h.factorial:ℝ)*(j+1+(h:ℝ))^h*‖x‖ := by
  let b : ℝ := j+1+4*(h:ℝ)
  let B : ℝ := 10*(j+1+(h:ℝ))
  have hb : 0≤b := by dsimp [b]; positivity
  have hB : 1≤B := by dsimp [B]; linarith [show (0:ℝ)≤h by positivity]
  have hWord : ∀ w : List Bool, w.length≤h → ‖alWord A w x‖≤b^w.length*‖x‖ :=
    fun w hw => band_word_bound A (gramBand A j) j hj hIter (gramBand_invariant A j)
      (gramBand_norm A j hj) h w hw x hx
  have hterm (p : SignedTokenWord) (hp : p∈expansionN u h) :
      ‖p.1‖=1 ∧ ‖tokenProduct A p.2 x‖≤2^h*B^h*‖x‖ := by
    obtain ⟨hsg,_,hl⟩ := expansionN_invariant u h p hp
    have hl' : wordLetters p.2≤h := by omega
    have ho := expansionN_order_bound u h hh p hp
    have hq : wordBounded p.2 ≤ h+1 := (wordBounded_le_length p.2).trans (le_of_eq (expansionN_wordlen u h p hp))
    refine ⟨hsg,?_⟩
    have hmix := token_mixed_bound A x b h hb hIter hWord p.2 hl'
    have hcost := tokenCost_upper b hb (h+1) p.2 hq
    have hbase : b+2*((h+1:ℕ):ℝ)≤B := by dsimp [b,B]; push_cast; linarith [show (0:ℝ)≤h by positivity]
    have hp1 : (2:ℝ)^wordOrders p.2≤2^h :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hp2 : (b+2*((h+1:ℕ):ℝ))^wordLetters p.2≤B^h :=
      (pow_le_pow_left₀ (by positivity) hbase _).trans (pow_le_pow_right₀ hB hl')
    have hfin : tokenCost b p.2≤2^h*B^h :=
      hcost.trans (mul_le_mul hp1 hp2 (by positivity) (by positivity))
    exact hmix.trans (mul_le_mul_of_nonneg_right hfin (norm_nonneg _))
  rw [expansionN_exact]
  have hsum := sumTerms_bound A (expansionN u h) x (2^h*B^h*‖x‖) (by positivity) hterm
  have hc : ((expansionN u h).length:ℝ)≤2^h*(h.factorial:ℝ) := by
    exact_mod_cast expansionN_count u h
  calc
    _ ≤ (2^h*(h.factorial:ℝ))*(2^h*B^h*‖x‖) :=
      hsum.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = _ := by
      dsimp [B]
      rw [show (40:ℝ)=2*2*10 by norm_num]
      simp only [mul_pow]
      ring

#print axioms iteratedN_band_bound
end
end YangEvenCuts
