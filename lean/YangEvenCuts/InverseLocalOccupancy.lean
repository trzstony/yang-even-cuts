import YangEvenCuts.InverseLocalFactorSign
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 400000
variable {n:ℕ}

theorem inverseCoord_surj (x:Fin (2*n)):∃ b i,coord b i=x:=by
  let i:Fin n:=⟨x.val/2,by omega⟩
  by_cases h:x.val%2=0
  · refine ⟨false,i,Fin.ext ?_⟩
    change 2*(x.val/2)=x.val
    omega
  · refine ⟨true,i,Fin.ext ?_⟩
    change 2*(x.val/2)+1=x.val
    omega

noncomputable def inverseOcc (S:Finset (Fin (2*n))) (i:Fin n):Finset Bool:=
  Finset.univ.filter (fun b=>coord b i∈S)

theorem inverseOcc_mem (S:Finset (Fin (2*n))) (i:Fin n) (b:Bool):
    b∈inverseOcc S i ↔ coord b i∈S:=by simp [inverseOcc]

theorem inverseOcc_injective:Function.Injective (inverseOcc (n:=n)):=by
  intro S T h
  ext x
  obtain ⟨b,i,rfl⟩:=inverseCoord_surj x
  rw [←inverseOcc_mem,←inverseOcc_mem,h]

noncomputable def inverseOccSet (f:Fin n→Finset Bool):Finset (Fin (2*n)):=
  Finset.univ.filter (fun x=>∃ b i,coord b i=x ∧ b∈f i)

theorem inverseOccSet_mem (f:Fin n→Finset Bool) (i:Fin n) (b:Bool):
    coord b i∈inverseOccSet f ↔ b∈f i:=by
  unfold inverseOccSet
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨b',i',h,hh⟩
    obtain ⟨rfl,rfl⟩:=coord_eq_tags h
    exact hh
  · exact fun h=>⟨b,i,rfl,h⟩

theorem inverseOcc_surjective:Function.Surjective (inverseOcc (n:=n)):=by
  intro f
  refine ⟨inverseOccSet f,?_⟩
  funext i
  ext b
  rw [inverseOcc_mem,inverseOccSet_mem]

noncomputable def inverseOccEquiv (n:ℕ):Finset (Fin (2*n))≃(Fin n→Finset Bool):=
  Equiv.ofBijective inverseOcc ⟨inverseOcc_injective,inverseOcc_surjective⟩

theorem inverseOcc_pair (I:Finset (Fin n)) (i:Fin n):
    inverseOcc (pairCoords I) i=if i∈I then Finset.univ else ∅:=by
  ext b
  rw [inverseOcc_mem,coord_mem]
  by_cases h:i∈I <;> simp [h]

theorem inverseOcc_union (S T:Finset (Fin (2*n))) (i:Fin n):
    inverseOcc (S∪T) i=inverseOcc S i∪inverseOcc T i:=by
  ext b
  simp only [inverseOcc_mem,Finset.mem_union]

theorem inverseOcc_disjoint (S T:Finset (Fin (2*n))):
    Disjoint S T ↔ ∀ i,Disjoint (inverseOcc S i) (inverseOcc T i):=by
  constructor
  · intro h i
    apply Finset.disjoint_left.mpr
    intro b hb ht
    exact Finset.disjoint_left.mp h ((inverseOcc_mem _ _ _).mp hb) ((inverseOcc_mem _ _ _).mp ht)
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx ht
    obtain ⟨b,i,rfl⟩:=inverseCoord_surj x
    exact Finset.disjoint_left.mp (h i) ((inverseOcc_mem _ _ _).2 hx) ((inverseOcc_mem _ _ _).2 ht)

theorem inverseOcc_card (T:Finset (Fin (2*n))):
    T.card=∑ i:Fin n,(inverseOcc T i).card:=by
  classical
  let F:((i:Fin n)×{b:Bool//b∈inverseOcc T i})→{x:Fin (2*n)//x∈T}:=fun q=>⟨coord q.2.val q.1,(inverseOcc_mem _ _ _).1 q.2.property⟩
  have hF:Function.Bijective F:=by
    constructor
    · intro ⟨i,b⟩ ⟨j,c⟩ h
      have H:=coord_eq_tags (congrArg Subtype.val h)
      obtain ⟨hb,hij⟩:=H
      change i=j at hij
      subst j
      have :b=c:=Subtype.ext hb
      subst c
      rfl
    · intro x
      obtain ⟨b,i,h⟩:=inverseCoord_surj x.val
      exact ⟨⟨i,⟨b,(inverseOcc_mem _ _ _).2 (h ▸ x.property)⟩⟩,Subtype.ext h⟩
  have H:=Fintype.card_congr (Equiv.ofBijective F hF)
  simpa [Fintype.card_sigma,Fintype.card_coe] using H.symm

end YangEvenCuts
