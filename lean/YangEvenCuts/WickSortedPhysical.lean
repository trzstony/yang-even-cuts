import YangEvenCuts.WickMarkedSorted
import YangEvenCuts.WickFamilySymmetricPhysical

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {d J s:ℕ}

theorem wickBoundedWord_ofFn (b:ℝ) (u:ι→WickBoundedLetter d J) (f:Fin s→ι) :
    wickBoundedWord b (List.ofFn (fun k=>u (f k)))=
      wickOrderedProduct (fun i=>wickFock b (gradeEmbed (u i).coeff)) f := by
  induction s with
  | zero => simp [wickBoundedWord,wickOrderedProduct]
  | succ s ih =>
    let f':Fin s→ι:=fun k=>f k.succ
    have he:f=Fin.cons (f 0) f':=by funext k; refine Fin.cases ?_ (fun j=>?_) k <;> simp [f']
    rw [he,wickOrderedProduct_cons,List.ofFn_succ,wickBoundedWord]
    simp only [Fin.cons_zero,Fin.cons_succ,ih]
    rfl

theorem wickSymmetricVector_wordAverage (b:ℝ) (u:ι→WickBoundedLetter d J) (ξ:Reused.Fk (Fin d)) (f:Fin s→ι) :
    wickSymmetricVector (wickSampleWord (fun i=>wickFock b (gradeEmbed (u i).coeff)) ξ) f=
      wickWordAverage b (Finset.univ:Finset (Equiv.Perm (Fin s))) (fun _=>(s.factorial:ℂ)⁻¹)
        (fun e=>List.ofFn (fun k=>u (f (e k)))) ξ := by
  unfold wickSymmetricVector wickWordAverage wickSampleWord
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,wickBoundedWord_ofFn]
  rfl

theorem wickSymmetricWordAverage_weights (s:ℕ) :
    (∑ e:Equiv.Perm (Fin s),‖(s.factorial:ℂ)⁻¹‖)=1 := by
  have hfac:(s.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero s
  simp [norm_inv,Fintype.card_perm,hfac]

end
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {n:ℕ}

attribute [local irreducible] wickFock gradeEmbed wickPhysicalTests WickTestClass
set_option maxHeartbeats 800000 in
theorem wickPhysical_sorted_vector (b α S μ:ℝ) (w₀:Form (2*n) 2) {q j s:ℕ}
    (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (ξ:PlaneFock n) (hξ:WickTestClass q (wickJ q) (wickM q) j (wickPhysicalTests b α S μ w₀) ξ)
    (u:ι→WickBoundedLetter (2*n) (wickJ q))
    (E:List (WickBoundedLetter (2*n) (wickJ q))) (hl:E.length+s≤3*wickM q)
    (hu:∀ i y,WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ‖wickFock b (gradeEmbed (u i).coeff) y‖≤1)
    (hE:∀ l∈E,∀ y,WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ‖wickFock b (gradeEmbed l.coeff) y‖≤1)
    (f:Fin s→ι) :
    let V:=wickSymmetricVector (wickSampleWord (fun i=>wickFock b (gradeEmbed (u i).coeff)) ξ) f
    ‖V‖≤1 ∧ ‖wickBoundedWord b E V‖≤max ‖V‖ (wickDelta q) := by
  dsimp only
  constructor
  · apply wickSymmetricVector_norm_le_one
    intro e
    unfold wickSampleWord
    rw [←wickBoundedWord_ofFn]
    apply wickPhysical_word_bound b α S μ w₀ hq hlarge hj hjJ hb hb' hd hα hα' hr ξ hξ
    · rw [List.length_ofFn]; omega
    · intro l hl y hy
      obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hl
      exact hu _ y hy
  · rw [wickSymmetricVector_wordAverage]
    have hlen:∀ e∈(Finset.univ:Finset (Equiv.Perm (Fin s))),E.length+(List.ofFn (fun k=>u (f (e k)))).length≤3*wickM q:=by
      intro e he
      rw [List.length_ofFn]
      exact hl
    exact @wickPhysical_continuation n b α S μ w₀ q j hq hlarge hj hjJ hb hb' hd hα hα' hr ξ hξ
      (Equiv.Perm (Fin s)) Finset.univ (fun _=>(s.factorial:ℂ)⁻¹) (fun e=>List.ofFn (fun k=>u (f (e k))))
      (wickSymmetricWordAverage_weights s).le E hlen hE

end
end YangEvenCuts
