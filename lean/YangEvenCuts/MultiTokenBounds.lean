import YangEvenCuts.ExpansionInvariants

/-! Multi-factor normal ordering, with no dimensional factor. Each
letter carries one cost b+2q, where q is the number of bounded factors
to its right. Commuting past one bounded factor splits that cost into
the swapped word and the consumed-letter word. -/
namespace YangEvenCuts
open scoped BigOperators

def tokenBounded : CommToken → ℕ
  | .letter _ => 0
  | .bounded _ => 1

def wordBounded (w : List CommToken) : ℕ := (w.map tokenBounded).sum

def wordInversions : List CommToken → ℕ
  | [] => 0
  | .letter _ :: w => wordBounded w + wordInversions w
  | .bounded _ :: w => wordInversions w

noncomputable def tokenCost (b : ℝ) : List CommToken → ℝ
  | [] => 1
  | .letter _ :: w => (b+2*(wordBounded w:ℝ))*tokenCost b w
  | .bounded v :: w => 2^v.length*tokenCost b w

theorem wordBounded_cons (t : CommToken) (w : List CommToken) :
    wordBounded (t::w)=tokenBounded t+wordBounded w := rfl

theorem wordBounded_append (w v : List CommToken) :
    wordBounded (w++v)=wordBounded w+wordBounded v := by
  simp [wordBounded,List.map_append,List.sum_append]

theorem wordBounded_le_length (w : List CommToken) : wordBounded w≤w.length := by
  induction w with
  | nil => decide
  | cons t w ih => cases t <;> simp_all [wordBounded,tokenBounded] <;> omega

theorem wordLetters_add_bounded (w : List CommToken) :
    wordLetters w+wordBounded w=w.length := by
  induction w with
  | nil => rfl
  | cons t w ih => cases t <;> simp_all [wordLetters,wordBounded,tokenLetters,tokenBounded] <;> omega

theorem tokenCost_nonneg (b : ℝ) (hb : 0≤b) (w : List CommToken) :
    0≤tokenCost b w := by
  induction w with
  | nil => norm_num [tokenCost]
  | cons t w ih => cases t <;> simp only [tokenCost] <;> positivity

theorem tokenCost_upper (b : ℝ) (hb : 0≤b) (q : ℕ) (w : List CommToken)
    (hq : wordBounded w≤q) :
    tokenCost b w ≤ 2^(wordOrders w)*(b+2*(q:ℝ))^(wordLetters w) := by
  induction w with
  | nil => simp [tokenCost,wordOrders,wordLetters]
  | cons t w ih =>
    have hw : wordBounded w≤q := by rw [wordBounded_cons] at hq; omega
    have hh := ih hw
    cases t with
    | letter u =>
      simp only [tokenCost,wordOrders,wordLetters,List.map_cons,List.sum_cons,tokenOrder,tokenLetters,zero_add]
      rw [pow_add, pow_one]
      have hc : b+2*(wordBounded w:ℝ) ≤ b+2*(q:ℝ) := by have h := (Nat.cast_le (α:=ℝ)).mpr hw; linarith
      have hmul := mul_le_mul hc hh (tokenCost_nonneg b hb w) (by positivity)
      simp only [wordOrders,wordLetters] at hmul
      convert hmul using 1 <;> ring
    | bounded v =>
      simp only [tokenCost,wordOrders,wordLetters,List.map_cons,List.sum_cons,tokenOrder,tokenLetters,zero_add,pow_add]
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (by ring_nf; exact le_rfl)

-- Adjacent swap and consumed branch have the same number of bounded factors.
theorem wordBounded_swap (p s : List CommToken) (u : Bool) (v : List Bool) :
    wordBounded (p++ .letter u :: .bounded v :: s) =
      wordBounded (p++ .bounded v :: .letter u :: s) ∧
    wordBounded (p++ .letter u :: .bounded v :: s) =
      wordBounded (p++ .bounded (u::v) :: s) := by
  simp [wordBounded_append,wordBounded_cons,tokenBounded]

theorem tokenCost_swap (b : ℝ) (p s : List CommToken) (u : Bool) (v : List Bool) :
    tokenCost b (p++ .letter u :: .bounded v :: s) =
      tokenCost b (p++ .bounded v :: .letter u :: s) +
      tokenCost b (p++ .bounded (u::v) :: s) := by
  induction p with
  | nil =>
    simp only [List.nil_append,tokenCost,wordBounded_cons,tokenBounded,List.length_cons,pow_succ]
    push_cast
    ring
  | cons t p ih =>
    cases t with
    | letter a =>
      simp only [List.cons_append,tokenCost]
      rw [ih]
      obtain ⟨h1,h2⟩ := wordBounded_swap p s u v
      rw [← h1,← h2]
      ring
    | bounded a =>
      simp only [List.cons_append,tokenCost]
      rw [ih]
      ring

theorem wordInv_swap (p s : List CommToken) (u : Bool) (v : List Bool) :
    wordInversions (p++ .letter u :: .bounded v :: s) =
      wordInversions (p++ .bounded v :: .letter u :: s)+1 ∧
    wordInversions (p++ .bounded (u::v) :: s) ≤
      wordInversions (p++ .letter u :: .bounded v :: s) := by
  induction p with
  | nil =>
    simp [wordInversions,wordBounded_cons,tokenBounded] <;> omega
  | cons t p ih =>
    obtain ⟨h1,h2⟩ := ih
    cases t with
    | letter a =>
      simp only [List.cons_append,wordInversions]
      obtain ⟨h3,h4⟩ := wordBounded_swap p s u v
      omega
    | bounded a =>
      simpa only [List.cons_append,wordInversions] using ⟨h1,h2⟩

theorem token_normal_or_swap (w : List CommToken) :
    (∃ v : List (List Bool), ∃ u : List Bool,
      w=v.map CommToken.bounded++u.map CommToken.letter) ∨
    (∃ p s : List CommToken, ∃ u : Bool, ∃ v : List Bool,
      w=p++ .letter u :: .bounded v :: s) := by
  induction w with
  | nil => exact Or.inl ⟨[],[],rfl⟩
  | cons t w ih =>
    rcases ih with ⟨v,u,hw⟩|⟨p,s,u,v,hw⟩
    · cases t with
      | bounded a => exact Or.inl ⟨a::v,u,by simp [hw]⟩
      | letter a =>
        cases v with
        | nil => exact Or.inl ⟨[],a::u,by simp [hw]⟩
        | cons b v =>
          exact Or.inr ⟨[],v.map CommToken.bounded++u.map CommToken.letter,a,b,by simp [hw]⟩
    · exact Or.inr ⟨t::p,s,u,v,by simp [hw]⟩

theorem tokenCost_letters (b : ℝ) (u : List Bool) :
    tokenCost b (u.map CommToken.letter)=b^u.length := by
  have hz (u : List Bool) : wordBounded (u.map CommToken.letter)=0 := by
    induction u with
    | nil => rfl
    | cons t u ih => simp [wordBounded_cons,tokenBounded,ih]
  induction u with
  | nil => simp [tokenCost]
  | cons t u ih => simp [tokenCost,hz,ih,pow_succ,mul_comm]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem tokenProduct_letters (A : EndOp E) (u : List Bool) :
    tokenProduct A (u.map CommToken.letter)=alWord A u := by
  induction u with
  | nil => rfl
  | cons t u ih => simp [tokenProduct,tokenOperator,alWord,ih]

theorem token_normal_bound (A : EndOp E) (x:E) (b : ℝ)
    (hIter : ∀ v : List Bool, ∀ y : E, ‖alIter A v y‖≤2^v.length*‖y‖)
    (v : List (List Bool)) (u : List Bool)
    (hWord : ‖alWord A u x‖≤b^u.length*‖x‖) :
    ‖tokenProduct A (v.map CommToken.bounded++u.map CommToken.letter) x‖ ≤
      tokenCost b (v.map CommToken.bounded++u.map CommToken.letter)*‖x‖ := by
  induction v with
  | nil => simpa [tokenCost_letters,tokenProduct_letters] using hWord
  | cons t v ih =>
    simp only [List.map_cons,List.cons_append,tokenProduct,tokenOperator,tokenCost,mul_apply_eq_comp]
    exact (hIter t _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by positivity))

theorem tokenProduct_swap (A : EndOp E) (p s : List CommToken) (u : Bool) (v : List Bool) :
    tokenProduct A (p++ .letter u :: .bounded v :: s) =
      tokenProduct A (p++ .bounded v :: .letter u :: s) +
      tokenProduct A (p++ .bounded (u::v) :: s) := by
  simp only [tokenProduct_append,tokenProduct,tokenOperator,alIter,opComm]
  noncomm_ring

/-- Bound a mixed word by normal ordering without a dimension factor. -/
theorem token_mixed_bound (A : EndOp E) (x:E) (b : ℝ) (s : ℕ) (hb:0≤b)
    (hIter : ∀ v : List Bool, ∀ y : E, ‖alIter A v y‖≤2^v.length*‖y‖)
    (hWord : ∀ w : List Bool, w.length≤s → ‖alWord A w x‖≤b^w.length*‖x‖)
    (w : List CommToken) (hw:wordLetters w≤s) :
    ‖tokenProduct A w x‖≤tokenCost b w*‖x‖ := by
  generalize hr : w.length+wordInversions w = r
  induction r using Nat.strong_induction_on generalizing w with
  | ind r ih =>
    rcases token_normal_or_swap w with ⟨v,u,he⟩|⟨p,z,u,v,he⟩
    · subst w
      have hu : u.length≤s := by
        have h1 : ∀ v : List (List Bool), wordLetters (v.map CommToken.bounded)=0 := by
          intro v; induction v <;> simp_all [wordLetters,tokenLetters]
        have h2 : ∀ u : List Bool, wordLetters (u.map CommToken.letter)=u.length := by
          intro u; induction u <;> simp_all [wordLetters,tokenLetters] <;> omega
        simpa only [wordLetters_append,h1,h2,zero_add] using hw
      exact token_normal_bound A x b hIter v u (hWord u hu)
    · subst w
      have hInv := wordInv_swap p z u v
      let w' := p++ .bounded v :: .letter u :: z
      let w'' := p++ .bounded (u::v) :: z
      have hrel : (p++ .letter u :: .bounded v :: z).length +
        wordInversions (p++ .letter u :: .bounded v :: z)=r := hr
      have hsmall : w'.length+wordInversions w'<r := by
        dsimp [w'] at *
        simp only [List.length_append,List.length_cons] at *
        omega
      have hsmall' : w''.length+wordInversions w''<r := by
        dsimp [w''] at *
        simp only [List.length_append,List.length_cons] at *
        omega
      have hw' : wordLetters w'≤s := by
        dsimp [w']
        simp [wordLetters_append,wordLetters,tokenLetters] at hw ⊢
        omega
      have hw'' : wordLetters w''≤s := by
        dsimp [w'']
        simp [wordLetters_append,wordLetters,tokenLetters] at hw ⊢
        omega
      have h' := ih _ hsmall w' hw' rfl
      have h'' := ih _ hsmall' w'' hw'' rfl
      rw [tokenProduct_swap,LinearMap.add_apply]
      refine (norm_add_le _ _).trans ((add_le_add h' h'').trans ?_)
      change tokenCost b (p++ .bounded v :: .letter u :: z)*‖x‖+
        tokenCost b (p++ .bounded (u::v) :: z)*‖x‖ ≤ _
      rw [tokenCost_swap]
      ring_nf
      exact le_rfl
#print axioms token_mixed_bound
end
end YangEvenCuts
