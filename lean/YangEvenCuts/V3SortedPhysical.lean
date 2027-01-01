import YangEvenCuts.V3ContinuationPhysical
import YangEvenCuts.WickSortedPhysical

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {n:ℕ}
attribute [local irreducible] wickFock gradeEmbed wickPhysicalTests V3TestClass
set_option maxHeartbeats 1000000
theorem v3Physical_sorted_vector (b B α S μ:ℝ) (w₀:Form (2*n) 2) {p q j s:ℕ}
    (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ p)
    (hBq:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n:ℕ):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (ξ:PlaneFock n) (hξ:V3TestClass p q (wickJ p) (wickM p) j (wickPhysicalTests b α S μ w₀) ξ)
    (u:ι→WickBoundedLetter (2*n) (wickJ p))
    (E:List (WickBoundedLetter (2*n) (wickJ p))) (hl:E.length+s≤3*wickM p)
    (hNu:∀ i,V3Normalized B (u i)) (hNE:∀ l∈E,V3Normalized B l)
    (hu:∀ i y,V3TestClass p q (wickJ p) (wickM p) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ‖wickFock b (gradeEmbed (u i).coeff) y‖≤1)
    (hE:∀ l∈E,∀ y,V3TestClass p q (wickJ p) (wickM p) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ‖wickFock b (gradeEmbed l.coeff) y‖≤1)
    (f:Fin s→ι) :
    let V:=wickSymmetricVector (wickSampleWord (fun i=>wickFock b (gradeEmbed (u i).coeff)) ξ) f
    ‖V‖≤1 ∧ ‖wickBoundedWord b E V‖≤max ‖V‖ (wickDelta p) := by
  dsimp only
  constructor
  · apply wickSymmetricVector_norm_le_one
    intro e
    unfold wickSampleWord
    rw [←wickBoundedWord_ofFn]
    apply v3Physical_word_bound b B α S μ w₀ hp hpq hlarge hj hjJ hBq hb hb' hd hα hα' hr ξ hξ
    · rw [List.length_ofFn]; omega
    · intro l hl
      obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hl
      exact hNu _
    · intro l hl y hy
      obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hl
      exact hu _ y hy
  · rw [wickSymmetricVector_wordAverage]
    have hlen:∀ e∈(Finset.univ:Finset (Equiv.Perm (Fin s))),E.length+(List.ofFn (fun k=>u (f (e k)))).length≤3*wickM p:=by
      intro e he
      rw [List.length_ofFn]
      exact hl
    exact @v3Physical_continuation n b B α S μ w₀ p q j hp hpq hlarge hj hjJ hBq hb hb' hd hα hα' hr ξ hξ
      (Equiv.Perm (Fin s)) Finset.univ (fun _=>(s.factorial:ℂ)⁻¹) (fun e=>List.ofFn (fun k=>u (f (e k))))
      (wickSymmetricWordAverage_weights s).le E (by intro e he l hl; obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hl; exact hNu _) hNE hlen hE


end
end YangEvenCuts
