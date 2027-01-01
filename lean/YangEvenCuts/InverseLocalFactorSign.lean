import YangEvenCuts.InversePairedProduct
import YangEvenCuts.ShuffleAlgebra
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 400000
variable {n:ℕ}

theorem inversePlaneSign_single (i:Fin n) (T:Finset (Fin (2*n))) (hd:Disjoint (pairCoords {i}) T):
    shuffleSign (pairCoords {i}) T=1:=by
  have hn:evenCoord i∉T:=fun h=>Finset.disjoint_left.mp hd (even_mem_pairCoords.mpr (Finset.mem_singleton_self _)) h
  have he:((pairCoords {i}).product T).filter (fun p=>p.2<p.1)=
    (pairCoords {i}).product (T.filter (fun j=>j<evenCoord i)):=by
    ext p
    obtain ⟨x,y⟩:=p
    constructor
    · intro hm
      obtain ⟨hm,hlt⟩:=Finset.mem_filter.mp hm
      obtain ⟨hx,hy⟩:=Finset.mem_product.mp hm
      apply Finset.mem_product.mpr
      refine ⟨hx,Finset.mem_filter.mpr ⟨hy,?_⟩⟩
      obtain ⟨b,k,hk,hxk⟩:=pairCoords_exists_coord hx
      have hk':k=i:=Finset.mem_singleton.mp hk
      subst k
      change x=coord b i at hxk
      subst x
      cases b
      · exact hlt
      · change y<oddCoord i at hlt
        apply Fin.lt_def.mpr
        have hh:y.val≠(evenCoord i).val:=fun e=>hn ((Fin.ext e) ▸ hy)
        simp only [oddCoord,Fin.lt_def] at hlt
        change y.val<2*i.val
        change y.val≠2*i.val at hh
        omega
    · intro hm
      obtain ⟨hx,hm⟩:=Finset.mem_product.mp hm
      obtain ⟨hy,hlt⟩:=Finset.mem_filter.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,?_⟩
      obtain ⟨b,k,hk,hxk⟩:=pairCoords_exists_coord hx
      have hk':k=i:=Finset.mem_singleton.mp hk
      subst k
      change x=coord b i at hxk
      subst x
      cases b
      · exact hlt
      · change y<oddCoord i
        simp only [Fin.lt_def,evenCoord,oddCoord] at hlt ⊢
        omega
  rw [shuffleSign,he,show ((pairCoords {i}).product (T.filter (fun j=>j<evenCoord i))).card=(pairCoords {i}).card*(T.filter (fun j=>j<evenCoord i)).card from Finset.card_product _ _,pairCoords_card,Finset.card_singleton,mul_one,pow_mul]
  norm_num

theorem inversePlaneSign (I:Finset (Fin n)) (T:Finset (Fin (2*n))) (hd:Disjoint (pairCoords I) T):
    shuffleSign (pairCoords I) T=1:=by
  induction I using Finset.induction_on with
  | empty => simp [pairCoords,shuffleSign]
  | insert i I hi ih =>
    rw [←Finset.singleton_union,pairCoords_union] at hd ⊢
    have hdis:Disjoint (pairCoords {i}) (pairCoords I):=(pairCoords_disjoint _ _).2 (Finset.disjoint_singleton_left.mpr hi)
    rw [shuffleSign_union_left _ _ _ hdis,inversePlaneSign_single i T (Finset.disjoint_union_left.mp hd).1,ih (Finset.disjoint_union_left.mp hd).2,one_mul]

end YangEvenCuts
