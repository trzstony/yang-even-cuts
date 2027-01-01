import YangEvenCuts.IteratedNExpansion

/-! The exact bookkeeping for the §4 commutator expansion: signs have
modulus one, factors grow by one, at most h letters remain, and total
bounded commutator order at most h−1. -/
namespace YangEvenCuts

def tokenLetters : CommToken → ℕ
  | .letter _ => 1
  | .bounded _ => 0

def tokenOrder : CommToken → ℕ
  | .letter _ => 0
  | .bounded v => v.length

def wordLetters (w : List CommToken) : ℕ := (w.map tokenLetters).sum
def wordOrders (w : List CommToken) : ℕ := (w.map tokenOrder).sum

theorem wordLetters_le (w : List CommToken) : wordLetters w ≤ w.length := by
  induction w with
  | nil => decide
  | cons t w ih => cases t <;> simp_all [wordLetters,tokenLetters] <;> omega

theorem wordLetters_append (w v : List CommToken) :
    wordLetters (w++v)=wordLetters w+wordLetters v := by simp [wordLetters,List.map_append,List.sum_append]

theorem wordOrders_append (w v : List CommToken) :
    wordOrders (w++v)=wordOrders w+wordOrders v := by simp [wordOrders,List.map_append,List.sum_append]

theorem differentiateToken_invariant (t : CommToken) (p : SignedTokenWord)
    (hp : p ∈ differentiateToken t) :
    ‖p.1‖=1 ∧ wordLetters p.2+tokenOrder t=tokenLetters t+wordOrders p.2 ∧
      wordLetters p.2 ≤ tokenLetters t+1 := by
  cases t with
  | letter u =>
    cases u <;> simp [differentiateToken] at hp <;> subst p <;>
      simp [wordLetters,wordOrders,tokenLetters,tokenOrder]
  | bounded v =>
    simp [differentiateToken] at hp
    rcases hp with h|h <;> subst p <;> simp [wordLetters,wordOrders,tokenLetters,tokenOrder] <;> omega

theorem differentiateWord_invariant (w : List CommToken) (p : SignedTokenWord)
    (hp : p ∈ differentiateWord w) :
    ‖p.1‖=1 ∧ wordLetters p.2+wordOrders w=wordLetters w+wordOrders p.2 ∧
      wordLetters p.2 ≤ wordLetters w+1 := by
  induction w generalizing p with
  | nil => simp [differentiateWord] at hp
  | cons t w ih =>
    simp only [differentiateWord,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,hq,he⟩|⟨q,hq,he⟩
    · subst p
      obtain ⟨h1,h2,h3⟩ := differentiateToken_invariant t q hq
      refine ⟨h1,?_,?_⟩ <;>
        simp only [Prod.snd,wordLetters_append,wordOrders_append,wordLetters,wordOrders,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at * <;> omega
    · subst p
      obtain ⟨h1,h2,h3⟩ := ih q hq
      refine ⟨h1,?_,?_⟩ <;>
        simp only [Prod.snd,wordLetters,wordOrders,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at * <;> omega

theorem expansionN_invariant (u : Bool) (h : ℕ) (p : SignedTokenWord) (hp : p ∈ expansionN u h) :
    ‖p.1‖=1 ∧ wordLetters p.2=1+wordOrders p.2 ∧
      wordLetters p.2≤max 1 h := by
  induction h generalizing p with
  | zero => simp [expansionN] at hp; subst p; simp [wordLetters,wordOrders,tokenLetters,tokenOrder]
  | succ h ih =>
    simp only [expansionN,List.mem_flatMap,differentiateTerm,List.mem_map] at hp
    obtain ⟨q,hq,r,hr,he⟩ := hp
    subst p
    obtain ⟨h1,h2,h3⟩ := ih q hq
    obtain ⟨hr1,hr2,hr3⟩ := differentiateWord_invariant q.2 r hr
    refine ⟨by simp [norm_mul,h1,hr1],by simp; omega,?_⟩
    cases h with
    | zero =>
      simp [expansionN] at hq
      subst q
      cases u <;> simp [differentiateWord,differentiateToken] at hr <;> subst r <;>
        simp [wordLetters,tokenLetters]
    | succ h => simp only [Prod.snd]; omega

theorem expansionN_order_bound (u : Bool) (h : ℕ) (hh : 1≤h)
    (p : SignedTokenWord) (hp : p ∈ expansionN u h) : wordOrders p.2≤h-1 := by
  obtain ⟨_,h1,h2⟩ := expansionN_invariant u h p hp
  omega

#print axioms expansionN_invariant
#print axioms expansionN_order_bound
end YangEvenCuts
