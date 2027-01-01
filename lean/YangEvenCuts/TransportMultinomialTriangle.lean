import YangEvenCuts.TransportMultinomialMarginal
import YangEvenCuts.TransportBinomialTail
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 450000

def transportMultiTriangle (n:ℕ):Finset (ℕ×ℕ):=
  ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).filter (fun p=>p.1+p.2≤n)

theorem transportMultiTriangle_mem (n:ℕ) (p:ℕ×ℕ):
    p∈transportMultiTriangle n↔p.1+p.2≤n:=by
  simp only [transportMultiTriangle,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

theorem transportMultiTriangle_sum (n:ℕ) (F:ℕ→ℕ→ℝ):
    ∑ p∈transportMultiTriangle n,F p.1 p.2=
      ∑ h∈Finset.range (n+1),∑ i∈Finset.range (n-h+1),F h i:=by
  unfold transportMultiTriangle
  rw [Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro h hh
  have hh':h≤n:=by have H:=Finset.mem_range.mp hh; omega
  have hs:Finset.range (n-h+1)⊆Finset.range (n+1):=Finset.range_mono (by omega)
  rw [←Finset.sum_subset hs (fun i hi hin=>by
    have hin':¬i<n-h+1:=fun H=>hin (Finset.mem_range.mpr H)
    have H:¬h+i≤n:=by omega
    simp [H])]
  apply Finset.sum_congr rfl
  intro i hi
  have hi':h+i≤n:=by have H:=Finset.mem_range.mp hi; omega
  simp [hi']

theorem transportMultiTriangle_total (r s t:ℕ) (hr:0<r) (hs:0 < s) (ht:0 < t):
    let n:=r+s+t
    ∑ p∈transportMultiTriangle n,transportMultinomialMass r s t p.1 p.2 (n-p.1-p.2)=1:=by
  dsimp only
  rw [transportMultiTriangle_sum (r+s+t) (fun h i=>transportMultinomialMass r s t h i (r+s+t-h-i))]
  exact transport_multinomial_total r s t hr hs ht

theorem transportMultiTriangle_swap_sum (n:ℕ) (F:ℕ×ℕ→ℝ):
    ∑ p∈transportMultiTriangle n,F p.swap=∑ p∈transportMultiTriangle n,F p:=by
  classical
  apply Finset.sum_bij (fun p _=>p.swap)
  · intro p hp
    rw [transportMultiTriangle_mem] at hp ⊢
    simp only [Prod.fst_swap,Prod.snd_swap]
    omega
  · intro p hp q hq he
    exact Prod.swap_injective he
  · intro p hp
    refine ⟨p.swap,?_,by simp⟩
    rw [transportMultiTriangle_mem] at hp ⊢
    simp only [Prod.fst_swap,Prod.snd_swap]
    omega
  · intro p hp
    rfl

theorem transportMultiTriangle_first_sum (r s t:ℕ) (hr:0<r) (hs:0 < s) (ht:0 < t) (P:ℕ→Prop) [DecidablePred P]:
    let n:=r+s+t
    ∑ p∈(transportMultiTriangle n).filter (fun p=>P p.1),transportMultinomialMass r s t p.1 p.2 (n-p.1-p.2)=
      ∑ h∈(Finset.range (n+1)).filter P,primitiveBinomialMass n ((r:ℝ)/n) h:=by
  dsimp only
  rw [Finset.sum_filter,transportMultiTriangle_sum (r+s+t) (fun h i=>if P h then transportMultinomialMass r s t h i (r+s+t-h-i) else 0),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h hh
  by_cases hp:P h
  · simp only [hp,if_true]
    exact transport_multinomial_first_marginal r s t h hr hs ht (by have he:=Finset.mem_range.mp hh; omega)
  · simp [hp]

theorem transportMultiTriangle_second_sum (r s t:ℕ) (hr:0<r) (hs:0 < s) (ht:0 < t) (P:ℕ→Prop) [DecidablePred P]:
    let n:=r+s+t
    ∑ p∈(transportMultiTriangle n).filter (fun p=>P p.2),transportMultinomialMass r s t p.1 p.2 (n-p.1-p.2)=
      ∑ h∈(Finset.range (n+1)).filter P,primitiveBinomialMass n ((s:ℝ)/n) h:=by
  dsimp only
  rw [Finset.sum_filter,←transportMultiTriangle_swap_sum]
  simp only [Prod.fst_swap,Prod.snd_swap]
  have h:∀ p:ℕ×ℕ, r+s+t-p.2-p.1=s+r+t-p.1-p.2:=by intro p; omega
  simp only [h,transport_multinomial_swap r s t]
  rw [show r+s+t=s+r+t by omega,←Finset.sum_filter]
  exact transportMultiTriangle_first_sum s r t hs hr ht P
end YangEvenCuts
