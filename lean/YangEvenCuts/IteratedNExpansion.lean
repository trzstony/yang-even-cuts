import YangEvenCuts.BandWordBounds

/-! Algebraic expansion of iterated commutators with N=A†A.
Every differentiation replaces exactly one factor by two, and has at
most two choices per factor.  This is the 2^h h! count in §4. -/
namespace YangEvenCuts
open scoped BigOperators

inductive CommToken where
  | letter : Bool → CommToken
  | bounded : List Bool → CommToken

abbrev SignedTokenWord := ℂ × List CommToken

def differentiateToken : CommToken → List SignedTokenWord
  | .letter false => [(-1,[.bounded [],.letter false])]
  | .letter true => [(1,[.letter true,.bounded []])]
  | .bounded v => [(1,[.letter true,.bounded (false::v)]),(1,[.bounded (true::v),.letter false])]

def differentiateWord : List CommToken → List SignedTokenWord
  | [] => []
  | t::w => (differentiateToken t).map (fun p => (p.1,p.2++w)) ++
      (differentiateWord w).map (fun p => (p.1,t::p.2))

def differentiateTerm (p : SignedTokenWord) : List SignedTokenWord :=
  (differentiateWord p.2).map (fun q => (p.1*q.1,q.2))

def expansionN (u : Bool) : ℕ → List SignedTokenWord
  | 0 => [(1,[.letter u])]
  | h+1 => (expansionN u h).flatMap differentiateTerm

theorem differentiateToken_length (t : CommToken) : (differentiateToken t).length ≤ 2 := by
  cases t with
  | letter u => cases u <;> decide
  | bounded v => simp [differentiateToken]

theorem differentiateToken_wordlen (t : CommToken) (p : SignedTokenWord) (hp : p ∈ differentiateToken t) :
    p.2.length = 2 := by
  cases t with
  | letter u => cases u <;> simp_all [differentiateToken]
  | bounded v => simp [differentiateToken] at hp; rcases hp with h|h <;> subst p <;> rfl

theorem differentiateWord_length (w : List CommToken) :
    (differentiateWord w).length ≤ 2*w.length := by
  induction w with
  | nil => simp [differentiateWord]
  | cons t w ih =>
    simp only [differentiateWord,List.length_append,List.length_map,List.length_cons]
    have h := differentiateToken_length t
    omega

theorem differentiateWord_wordlen (w : List CommToken) (p : SignedTokenWord)
    (hp : p ∈ differentiateWord w) : p.2.length=w.length+1 := by
  induction w generalizing p with
  | nil => simp [differentiateWord] at hp
  | cons t w ih =>
    simp only [differentiateWord,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,hq,he⟩|⟨q,hq,he⟩
    · subst p
      simp [differentiateToken_wordlen t q hq]
      omega
    · subst p
      simp [ih q hq]

theorem expansionN_wordlen (u : Bool) (h : ℕ) (p : SignedTokenWord) (hp : p ∈ expansionN u h) :
    p.2.length=h+1 := by
  induction h generalizing p with
  | zero => simp [expansionN] at hp; subst p; rfl
  | succ h ih =>
    simp only [expansionN,List.mem_flatMap,differentiateTerm,List.mem_map] at hp
    obtain ⟨q,hq,r,hr,he⟩ := hp
    subst p
    simp [differentiateWord_wordlen q.2 r hr,ih q hq]

theorem expansionN_count (u : Bool) (h : ℕ) : (expansionN u h).length ≤ 2^h * h.factorial := by
  induction h with
  | zero => simp [expansionN]
  | succ h ih =>
    have hc (p : SignedTokenWord) (hp : p ∈ expansionN u h) :
        (differentiateTerm p).length ≤ 2*(h+1) := by
      simp only [differentiateTerm,List.length_map]
      exact (differentiateWord_length p.2).trans (by rw [expansionN_wordlen u h p hp])
    have ha : ∀ (l : List SignedTokenWord), (∀ p∈l, (differentiateTerm p).length ≤ 2*(h+1)) →
        (l.flatMap differentiateTerm).length ≤ l.length*(2*(h+1)) := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih' =>
        intro hl
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
        have h1 := hl p (List.mem_cons_self)
        have h2 := ih' (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        omega
    rw [expansionN]
    calc
      _ ≤ (expansionN u h).length*(2*(h+1)) := ha _ hc
      _ ≤ (2^h*h.factorial)*(2*(h+1)) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,Nat.factorial_succ]; ring

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def tokenOperator (A : EndOp E) : CommToken → EndOp E
  | .letter u => alLetter A u
  | .bounded v => alIter A v

noncomputable def tokenProduct (A : EndOp E) : List CommToken → EndOp E
  | [] => 1
  | t::w => tokenOperator A t * tokenProduct A w

noncomputable def sumTerms (A : EndOp E) (l : List SignedTokenWord) : EndOp E :=
  (l.map (fun p => p.1 • tokenProduct A p.2)).sum

theorem tokenProduct_append (A : EndOp E) (w v : List CommToken) :
    tokenProduct A (w++v)=tokenProduct A w*tokenProduct A v := by
  induction w with
  | nil => simp [tokenProduct]
  | cons t w ih => simp [tokenProduct,ih,mul_assoc]

theorem differentiateToken_exact (A : EndOp E) (t : CommToken) :
    opComm (alN A) (tokenOperator A t) = sumTerms A (differentiateToken t) := by
  cases t with
  | letter u =>
    cases u <;> simp [tokenOperator,alN_letter,differentiateToken,sumTerms,tokenProduct,alIter]
  | bounded v =>
    simp only [differentiateToken,sumTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      one_smul,tokenProduct,tokenOperator,alIter,one_mul,mul_one,add_zero]
    unfold alN alLetter opComm
    simp
    noncomm_ring

theorem sumTerms_append (A : EndOp E) (l r : List SignedTokenWord) :
    sumTerms A (l++r)=sumTerms A l+sumTerms A r := by
  simp [sumTerms,List.map_append,List.sum_append]

theorem sumTerms_append_word (A : EndOp E) (l : List SignedTokenWord) (w : List CommToken) :
    sumTerms A (l.map (fun p => (p.1,p.2++w))) = sumTerms A l * tokenProduct A w := by
  induction l with
  | nil => simp [sumTerms]
  | cons p l ih =>
    simp only [sumTerms,List.map_cons,List.sum_cons,tokenProduct_append,← smul_mul_assoc,add_mul] at *
    rw [ih]

theorem sumTerms_prepend_token (A : EndOp E) (l : List SignedTokenWord) (t : CommToken) :
    sumTerms A (l.map (fun p => (p.1,t::p.2))) = tokenOperator A t * sumTerms A l := by
  induction l with
  | nil => simp [sumTerms]
  | cons p l ih =>
    simp only [sumTerms,List.map_cons,List.sum_cons,tokenProduct,← mul_smul_comm,mul_add] at *
    rw [ih]

theorem differentiateWord_exact (A : EndOp E) (w : List CommToken) :
    opComm (alN A) (tokenProduct A w)=sumTerms A (differentiateWord w) := by
  induction w with
  | nil => simp [tokenProduct,opComm,differentiateWord,sumTerms]
  | cons t w ih =>
    rw [tokenProduct,opComm_product_right,differentiateToken_exact,ih,
      differentiateWord,sumTerms_append,sumTerms_append_word,sumTerms_prepend_token]

theorem sumTerms_smul (A : EndOp E) (l : List SignedTokenWord) (c : ℂ) :
    sumTerms A (l.map (fun p => (c*p.1,p.2))) = c • sumTerms A l := by
  induction l with
  | nil => simp [sumTerms]
  | cons p l ih =>
    simp only [sumTerms,List.map_cons,List.sum_cons,smul_add,← smul_smul] at *
    rw [ih]

theorem opComm_scalar (A B : EndOp E) (c : ℂ) :
    opComm A (c • B)=c • opComm A B := by
  unfold opComm
  simp [mul_smul_comm,smul_mul_assoc,smul_sub]

theorem differentiateTerms_exact (A : EndOp E) (l : List SignedTokenWord) :
    opComm (alN A) (sumTerms A l)=sumTerms A (l.flatMap differentiateTerm) := by
  induction l with
  | nil => simp [sumTerms,opComm]
  | cons p l ih =>
    rw [List.flatMap_cons,sumTerms_append]
    change opComm (alN A) (p.1 • tokenProduct A p.2 + sumTerms A l) = _
    rw [opComm_add_right,opComm_scalar,differentiateWord_exact,ih]
    unfold differentiateTerm
    rw [sumTerms_smul]

theorem expansionN_exact (A : EndOp E) (u : Bool) (h : ℕ) :
    ((opComm (alN A))^[h] (alLetter A u)) = sumTerms A (expansionN u h) := by
  induction h with
  | zero => simp [expansionN,sumTerms,tokenProduct,tokenOperator]
  | succ h ih =>
    rw [Function.iterate_succ_apply',ih,expansionN,differentiateTerms_exact]

#print axioms expansionN_exact
#print axioms expansionN_count
#print axioms differentiateWord_exact
end
end YangEvenCuts
