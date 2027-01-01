import YangEvenCuts.WickDoubleFormula

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

abbrev WickLossIndex (d a c:ℕ) :=
  Σ h:{h:ℕ // h∈Finset.Icc 1 (min a c)},
    Σ l:{l:ℕ // l∈Finset.Icc 1 h.val},
      DetIndex (d+d) l.val × DetIndex (d+d) (h.val-l.val)

def wickLossPairs (d a c:ℕ) : Finset (Finset (WickLabel d) × Finset (WickLabel d)) :=
  Finset.univ.filter (fun p=>p.1.Nonempty ∧ p.1.card+p.2.card≤min a c)

def wickLossIndex_pair {a c:ℕ} (x:WickLossIndex d a c) :
    Finset (WickLabel d) × Finset (WickLabel d) := (x.2.2.1.val,x.2.2.2.val)

theorem wickLossIndex_pair_mem {a c:ℕ} (x:WickLossIndex d a c) :
    wickLossIndex_pair x∈wickLossPairs d a c := by
  rcases x with ⟨h,l,I,K⟩
  have hh:=Finset.mem_Icc.mp h.property
  have hl:=Finset.mem_Icc.mp l.property
  simp only [wickLossPairs,Finset.mem_filter,Finset.mem_univ,true_and,wickLossIndex_pair]
  refine ⟨Finset.card_pos.mp (by rw [I.property]; omega),?_⟩
  rw [I.property,K.property]
  omega

def wickLossIndex_of_pair {a c:ℕ}
    (p:Finset (WickLabel d) × Finset (WickLabel d)) (hp:p∈wickLossPairs d a c) :
    WickLossIndex d a c := by
  have he:=Finset.mem_filter.mp hp
  have hI:1≤p.1.card:=Finset.card_pos.mpr he.2.1
  have hh:p.1.card+p.2.card≤min a c:=he.2.2
  exact ⟨⟨p.1.card+p.2.card,Finset.mem_Icc.mpr ⟨by omega,hh⟩⟩,
    ⟨p.1.card,Finset.mem_Icc.mpr ⟨hI,Nat.le_add_right _ _⟩⟩,
    ⟨p.1,rfl⟩,⟨p.2,by simp⟩⟩

theorem wickLossIndex_pair_inverse {a c:ℕ} (p:Finset (WickLabel d) × Finset (WickLabel d))
    (hp:p∈wickLossPairs d a c) :
    wickLossIndex_pair (wickLossIndex_of_pair p hp)=p := by rfl

theorem wickLossIndex_pair_injective {a c:ℕ} : Function.Injective (wickLossIndex_pair (d:=d) (a:=a) (c:=c)) := by
  rintro ⟨h,l,I,K⟩ ⟨h',l',I',K'⟩ he
  have hI:I.val=I'.val:=congrArg Prod.fst he
  have hK:K.val=K'.val:=congrArg Prod.snd he
  have hl:l.val=l'.val:=by rw [←I.property,←I'.property,hI]
  have hh:h.val=h'.val:=by
    have hC:=congrArg Finset.card hK
    rw [K.property,K'.property] at hC
    have h₁:= (Finset.mem_Icc.mp l.property).2
    have h₂:= (Finset.mem_Icc.mp l'.property).2
    omega
  have hhe:h=h':=Subtype.ext hh
  subst h'
  have hle:l=l':=Subtype.ext hl
  subst l'
  have heI:I=I':=Subtype.ext hI
  have heK:K=K':=Subtype.ext hK
  subst I'; subst K'; rfl

theorem wickLossIndex_sum {a c:ℕ} {R:Type*} [AddCommMonoid R]
    (F:Finset (WickLabel d)→Finset (WickLabel d)→R) :
    (∑ p∈wickLossPairs d a c,F p.1 p.2)=∑ x:WickLossIndex d a c,F (wickLossIndex_pair x).1 (wickLossIndex_pair x).2 := by
  classical
  symm
  apply Finset.sum_bij (fun x _=>wickLossIndex_pair x)
  · intro x _
    exact wickLossIndex_pair_mem x
  · intro x _ y _ he
    exact wickLossIndex_pair_injective he
  · intro p hp
    exact ⟨wickLossIndex_of_pair p hp,Finset.mem_univ _,wickLossIndex_pair_inverse p hp⟩
  · intro x _
    rfl

end
end YangEvenCuts
