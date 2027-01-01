import YangEvenCuts.TransportInterpolation
namespace YangEvenCuts
open Filter Set
open scoped Topology

noncomputable def transportLerpMap (G:ℤ→TransportSymbolFunctional) (y:ℝ):TransportSymbolFunctional:=
  ((1-transportFrac y:ℝ):ℂ) • G ⌊y⌋+((transportFrac y:ℝ):ℂ) • G (⌊y⌋+1)
noncomputable def transportInterpMap (m:ℤ) (G:ℤ→TransportSymbolFunctional) (y:ℝ):TransportSymbolFunctional:=
  transportLerpMap G (transportClamp m y)
theorem transportInterpMap_apply (m:ℤ) (G:ℤ→TransportSymbolFunctional) (y:ℝ) (f:TransportSymbol):
    transportInterpMap m G y f=transportInterp1 m (fun j=>G j f) y:=rfl

theorem transportEdge_convex (S:Set (ℝ × ℝ)) (v:TransportSymbol)
    (F₀ F₁ G₀ G₁:TransportSymbolFunctional) (ρ δ t:ℝ)
    (h₀:TransportEdgeHyp S v F₀ G₀ ρ δ) (h₁:TransportEdgeHyp S v F₁ G₁ ρ δ) (ht:0≤t) (ht1:t≤1):
    TransportEdgeHyp S v (((1-t:ℝ):ℂ) • F₀+(t:ℂ) • F₁) (((1-t:ℝ):ℂ) • G₀+(t:ℂ) • G₁) ρ δ:=by
  have hc:0≤1-t:=by linarith
  have hnorm (p q:ℂ) (B:ℝ) (hp:‖p‖≤B) (hq:‖q‖≤B):‖((1-t:ℝ):ℂ)*p+(t:ℂ)*q‖≤B:=by
    calc
      _≤‖((1-t:ℝ):ℂ)*p‖+‖(t:ℂ)*q‖:=norm_add_le _ _
      _=(1-t)*‖p‖+t*‖q‖:=by
        rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hc,abs_of_nonneg ht]
      _≤(1-t)*B+t*B:=add_le_add (mul_le_mul_of_nonneg_left hp hc) (mul_le_mul_of_nonneg_left hq ht)
      _=_:=by ring
  refine ⟨h₀.hρ,h₀.hδ,?_,?_,?_⟩
  · intro f M hf
    exact hnorm _ _ _ (h₀.boundF f M hf) (h₁.boundF f M hf)
  · intro f M hf
    exact hnorm _ _ _ (h₀.boundG f M hf) (h₁.boundG f M hf)
  · intro f M hf
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [show ((1-t:ℝ):ℂ)*G₀ f+(t:ℂ)*G₁ f-
       (((1-t:ℝ):ℂ)*F₀ (fun p=>Complex.exp (-v p)*f p)+(t:ℂ)*F₁ (fun p=>Complex.exp (-v p)*f p))=
       ((1-t:ℝ):ℂ)*(G₀ f-F₀ (fun p=>Complex.exp (-v p)*f p))+
       (t:ℂ)*(G₁ f-F₁ (fun p=>Complex.exp (-v p)*f p)) by ring]
    exact hnorm _ _ _ (h₀.diff f M hf) (h₁.diff f M hf)

theorem transportEdge_interp_map (S:Set (ℝ × ℝ)) (v:TransportSymbol) (m:ℤ) (F G:ℤ→TransportSymbolFunctional)
    (ρ δ y:ℝ) (h:∀ j,TransportEdgeHyp S v (F j) (G j) ρ δ):
    TransportEdgeHyp S v (transportInterpMap m F y) (transportInterpMap m G y) ρ δ:=by
  unfold transportInterpMap transportLerpMap
  have hh:=transportFrac_bounds (transportClamp m y)
  exact transportEdge_convex S v _ _ _ _ ρ δ _ (h _) (h _) hh.1 hh.2

theorem transportInterp2_swap (m n:ℤ) (F:ℤ→ℤ→ℂ) (x y:ℝ):
    transportInterp2 m n F x y=transportInterp2 n m (fun j i=>F i j) y x:=by
  unfold transportInterp2 transportInterp1 transportLerp
  ring

theorem transport_bilinear_error_first (S:Set (ℝ × ℝ)) (v f:TransportSymbol)
    (m n:ℤ) (F:ℤ→ℤ→TransportSymbolFunctional) (ρ δ M L Q x y:ℝ) (i:ℤ)
    (h:∀ j,TransportEdgeHyp S v (F i j) (F (i+1) j) ρ δ)
    (hv:TransportFourierCost S v Q) (hf:TransportFourierCost S f M)
    (h₁:TransportFourierCost S (fun p=>v p*f p) (M*L))
    (h₂:TransportFourierCost S (fun p=>v p^2*f p) (M*L^2))
    (hL:0≤L) (hm₁:-(m:ℝ)<x) (hm₂:x<m) (hi:(i:ℝ)<x) (hi':x<(i:ℝ)+1):
    ‖deriv (fun x'=>transportInterp2 m n (fun k j=>F k j f) x' y) x+
      transportInterp2 m n (fun k j=>F k j (fun p=>v p*f p)) x y‖≤
      δ*M*(1+L)+2*ρ*(M*L^2)*Real.exp Q:=by
  let F' := fun k=>transportInterpMap n (F k) y
  have hedge:=transportEdge_interp_map S v n (F i) (F (i+1)) ρ δ y h
  have hderiv:=transportInterp1_hasDeriv_cell m (fun k=>F' k f) i x hm₁ hm₂ hi hi'
  have hcell:=transportInterp1_cell m (fun k=>F' k (fun p=>v p*f p)) i x hm₁.le hm₂.le hi.le hi'
  change ‖deriv (transportInterp1 m (fun k=>F' k f)) x+
    transportInterp1 m (fun k=>F' k (fun p=>v p*f p)) x‖≤_
  rw [hderiv.deriv,hcell]
  exact transport_edge_error S v f (F' i) (F' (i+1)) ρ δ M L Q (x-i)
    hedge hv hf h₁ h₂ hL (by linarith) (by linarith)

theorem transport_bilinear_error_second (S:Set (ℝ × ℝ)) (v f:TransportSymbol)
    (m n:ℤ) (F:ℤ→ℤ→TransportSymbolFunctional) (ρ δ M L Q x y:ℝ) (j:ℤ)
    (h:∀ i,TransportEdgeHyp S v (F i j) (F i (j+1)) ρ δ)
    (hv:TransportFourierCost S v Q) (hf:TransportFourierCost S f M)
    (h₁:TransportFourierCost S (fun p=>v p*f p) (M*L))
    (h₂:TransportFourierCost S (fun p=>v p^2*f p) (M*L^2))
    (hL:0≤L) (hm₁:-(n:ℝ)<y) (hm₂:y<n) (hi:(j:ℝ)<y) (hi':y<(j:ℝ)+1):
    ‖deriv (fun y'=>transportInterp2 m n (fun k j=>F k j f) x y') y+
      transportInterp2 m n (fun k j=>F k j (fun p=>v p*f p)) x y‖≤
      δ*M*(1+L)+2*ρ*(M*L^2)*Real.exp Q:=by
  have he:(fun y'=>transportInterp2 m n (fun k j=>F k j f) x y')=
    (fun y'=>transportInterp2 n m (fun k j=>F j k f) y' x):=funext (fun _=>transportInterp2_swap _ _ _ _ _)
  rw [he,transportInterp2_swap]
  exact transport_bilinear_error_first S v f n m (fun k j=>F j k) ρ δ M L Q y x j h hv hf h₁ h₂ hL hm₁ hm₂ hi hi'

theorem transport_bilinear_clamped_first (S:Set (ℝ × ℝ)) (v f:TransportSymbol)
    (m n:ℤ) (F:ℤ→ℤ→TransportSymbolFunctional) (ρ M L x y:ℝ)
    (hm:0≤m) (hρ:0≤ρ) (hM:0≤M) (hL:0≤L)
    (h:∀ i j g N,TransportFourierCost S g N→‖F i j g‖≤ρ*N)
    (h₁:TransportFourierCost S (fun p=>v p*f p) (M*L))
    (hx:x < -(m:ℝ) ∨ (m:ℝ)<x):
    ‖deriv (fun x'=>transportInterp2 m n (fun k j=>F k j f) x' y) x+
      transportInterp2 m n (fun k j=>F k j (fun p=>v p*f p)) x y‖≤ρ*(M*L):=by
  have hd:HasDerivAt (fun x'=>transportInterp2 m n (fun k j=>F k j f) x' y) 0 x:=by
    change HasDerivAt (transportInterp1 m _) 0 x
    rcases hx with hx|hx
    · exact transportInterp1_hasDeriv_lower m _ hm x hx
    · exact transportInterp1_hasDeriv_upper m _ hm x hx
  rw [hd.deriv,zero_add]
  exact transportInterp2_bounds m n _ _ (by positivity) (fun i j=>h i j _ _ h₁) x y
end YangEvenCuts
