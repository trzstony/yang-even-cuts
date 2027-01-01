import YangEvenCuts.TransportMultinomialTriangle
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 450000

theorem transport_sum_filter_union_le {α:Type*} (s:Finset α) (f:α→ℝ) (hf:∀ i∈s,0≤f i)
    (P Q:α→Prop) [DecidablePred P] [DecidablePred Q]:
    ∑ i∈s.filter (fun i=>P i∨Q i),f i≤∑ i∈s.filter P,f i+∑ i∈s.filter Q,f i:=by
  rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hp:P i <;> by_cases hq:Q i <;> simp [hp,hq,hf i hi]

theorem transport_binomial_abs_cutoff (n:ℕ) (p u:ℝ) (hp:0≤p) (hp1:p≤1)
    (hμ:0<(n:ℝ)*p) (hu:0≤u) (huμ:u≤(n:ℝ)*p/2):
    ∑ j∈(Finset.range (n+1)).filter (fun j:ℕ=>u≤ |(j:ℝ)-(n:ℝ)*p|),primitiveBinomialMass n p j≤
      2*Real.exp (-u^2/(3*((n:ℝ)*p))):=by
  classical
  have hsub:(Finset.range (n+1)).filter (fun j:ℕ=>u≤ |(j:ℝ)-(n:ℝ)*p|)⊆
      (Finset.range (n+1)).filter (fun j:ℕ=>(n:ℝ)*p+u≤j ∨ (j:ℝ)≤(n:ℝ)*p-u):=by
    intro j hj
    obtain ⟨hm,h⟩:=Finset.mem_filter.mp hj
    rw [le_abs] at h
    exact Finset.mem_filter.mpr ⟨hm,by rcases h with h|h; exact Or.inl (by linarith); exact Or.inr (by linarith)⟩
  calc
    _≤∑ j∈(Finset.range (n+1)).filter (fun j:ℕ=>(n:ℝ)*p+u≤j ∨ (j:ℝ)≤(n:ℝ)*p-u),primitiveBinomialMass n p j:=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _=>primitiveBinomialMass_nonneg n p hp hp1 j)
    _≤_+_:=transport_sum_filter_union_le _ _ (fun j _=>primitiveBinomialMass_nonneg n p hp hp1 j) _ _
    _≤_:=by linarith [transport_binomial_upper_cutoff n p u hp hp1 hμ hu huμ,transport_binomial_lower_cutoff n p u hp hp1 hμ hu huμ]

theorem transport_multi_bad_tail (r s t:ℕ) (hr:0<r) (hs:0 < s) (ht:0 < t)
    (u v:ℝ) (hu:0≤u) (hv:0≤v) (huR:u≤(r:ℝ)/2) (hvS:v≤(s:ℝ)/2):
    let n:=r+s+t
    ∑ p∈(transportMultiTriangle n).filter (fun p=>u < |(p.1:ℝ)-r| ∨ v < |(p.2:ℝ)-s|),
      transportMultinomialMass r s t p.1 p.2 (n-p.1-p.2)≤
        2*Real.exp (-u^2/(3*(r:ℝ)))+2*Real.exp (-v^2/(3*(s:ℝ))):=by
  classical
  dsimp only
  let n:=r+s+t
  have hn0:0<(n:ℝ):=by unfold n; positivity
  have hr':0<(r:ℝ):=by exact_mod_cast hr
  have hs':0<(s:ℝ):=by exact_mod_cast hs
  have hR:(n:ℝ)*((r:ℝ)/n)=r:=by field_simp
  have hS:(n:ℝ)*((s:ℝ)/n)=s:=by field_simp
  have hRn:(r:ℝ)≤n:=by unfold n; exact_mod_cast (show r≤r+s+t by omega)
  have hSn:(s:ℝ)≤n:=by unfold n; exact_mod_cast (show s≤r+s+t by omega)
  have h₁:=transport_binomial_abs_cutoff n ((r:ℝ)/n) u (by positivity)
    ((div_le_one hn0).2 hRn) (by rw [hR]; exact hr') hu (by rw [hR]; exact huR)
  have h₂:=transport_binomial_abs_cutoff n ((s:ℝ)/n) v (by positivity)
    ((div_le_one hn0).2 hSn) (by rw [hS]; exact hs') hv (by rw [hS]; exact hvS)
  rw [hR] at h₁
  rw [hS] at h₂
  let F:=fun p:ℕ×ℕ=>transportMultinomialMass r s t p.1 p.2 (n-p.1-p.2)
  have hF:∀ p∈transportMultiTriangle n,0≤F p:=fun p _=>(transportMultinomialMass_pos r s t _ _ _ hr hs ht).le
  change ∑ p∈(transportMultiTriangle n).filter (fun p=>u < |(p.1:ℝ)-r| ∨ v < |(p.2:ℝ)-s|),F p≤_
  apply (transport_sum_filter_union_le _ F hF _ _).trans
  have hsub₁:(Finset.range (n+1)).filter (fun h:ℕ=>u < |(h:ℝ)-r|)⊆
      (Finset.range (n+1)).filter (fun h:ℕ=>u≤ |(h:ℝ)-r|):=by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1,hi.2.le⟩
  have hsub₂:(Finset.range (n+1)).filter (fun h:ℕ=>v < |(h:ℝ)-s|)⊆
      (Finset.range (n+1)).filter (fun h:ℕ=>v≤ |(h:ℝ)-s|):=by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1,hi.2.le⟩
  unfold F
  rw [transportMultiTriangle_first_sum r s t hr hs ht (fun h:ℕ=>u < |(h:ℝ)-r|),
    transportMultiTriangle_second_sum r s t hr hs ht (fun h:ℕ=>v < |(h:ℝ)-s|)]
  exact add_le_add ((Finset.sum_le_sum_of_subset_of_nonneg hsub₁
    (fun j _ _=>primitiveBinomialMass_nonneg n _ (by positivity) ((div_le_one hn0).2 hRn) j)).trans h₁)
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub₂
    (fun j _ _=>primitiveBinomialMass_nonneg n _ (by positivity) ((div_le_one hn0).2 hSn) j)).trans h₂)
end YangEvenCuts
