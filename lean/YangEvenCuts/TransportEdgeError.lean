import YangEvenCuts.TransportCostSeries
namespace YangEvenCuts

abbrev TransportSymbol := ℝ × ℝ→ℂ
abbrev TransportSymbolFunctional := TransportSymbol→ₗ[ℂ] ℂ

structure TransportEdgeHyp (S:Set (ℝ × ℝ)) (v:TransportSymbol)
    (F G:TransportSymbolFunctional) (ρ δ:ℝ):Prop where
  hρ:0≤ρ
  hδ:0≤δ
  boundF:∀ f M, TransportFourierCost S f M→‖F f‖≤ρ*M
  boundG:∀ f M, TransportFourierCost S f M→‖G f‖≤ρ*M
  diff:∀ f M, TransportFourierCost S f M→‖G f-F (fun p=>Complex.exp (-v p)*f p)‖≤δ*M

theorem transport_edge_error (S:Set (ℝ × ℝ)) (v f:TransportSymbol)
    (F G:TransportSymbolFunctional) (ρ δ M L Q t:ℝ)
    (h:TransportEdgeHyp S v F G ρ δ) (hv:TransportFourierCost S v Q)
    (hf:TransportFourierCost S f M) (h₁:TransportFourierCost S (fun p=>v p*f p) (M*L))
    (h₂:TransportFourierCost S (fun p=>v p^2*f p) (M*L^2))
    (hL:0≤L) (ht:0≤t) (ht1:t≤1):
    ‖G f-F f+(((1-t:ℝ):ℂ)*F (fun p=>v p*f p)+(t:ℂ)*G (fun p=>v p*f p))‖≤
      δ*M*(1+L)+2*ρ*(M*L^2)*Real.exp Q:=by
  let a:=fun p=>Complex.exp (-v p)*f p
  let b:=fun p=>v p*f p
  let c:=fun p=>Complex.exp (-v p)*b p
  let d:=fun p=>v p^2*f p
  let q₁:=fun p=>transportExpTail 1 (v p)
  let q₂:=fun p=>transportExpTail 2 (v p)
  have hq₁:=transportCost_expTail hv 1
  have hq₂:=transportCost_expTail hv 2
  have hrem₂:TransportFourierCost S (a-f+b) ((M*L^2)*Real.exp Q):=by
    apply transportCost_congr (transportCost_product h₂ hq₂)
    intro p _
    change v p^2*f p*transportExpTail 2 (v p)=Complex.exp (-v p)*f p-f p+v p*f p
    rw [mul_right_comm,transportExpTail_two]
    ring
  have hrem₁:TransportFourierCost S (c-b) ((M*L^2)*Real.exp Q):=by
    have htemp:=transportCost_scale (transportCost_product h₂ hq₁) (-1:ℂ)
    rw [norm_neg,norm_one,one_mul] at htemp
    apply transportCost_congr htemp
    intro p _
    change -1*(v p^2*f p*transportExpTail 1 (v p))=Complex.exp (-v p)*(v p*f p)-v p*f p
    calc
      _=v p*f p*((-v p)*transportExpTail 1 (v p)):=by ring
      _=_:=by rw [transportExpTail_one]; ring
  have ha:=h.diff f M hf
  have hb:=h.diff b (M*L) h₁
  have hc:=h.boundF _ _ hrem₂
  have hd:=h.boundF _ _ hrem₁
  have eq:G f-F f+(((1-t:ℝ):ℂ)*F b+(t:ℂ)*G b)=
    (G f-F a)+F (a-f+b)+(t:ℂ)*((G b-F c)+F (c-b)):=by
    simp only [map_add,map_sub,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  change ‖G f-F f+(((1-t:ℝ):ℂ)*F b+(t:ℂ)*G b)‖≤_
  rw [eq]
  have he:‖G b-F c+F (c-b)‖≤δ*(M*L)+ρ*((M*L^2)*Real.exp Q):=(norm_add_le _ _).trans (add_le_add hb hd)
  have he':‖(t:ℂ)*(G b-F c+F (c-b))‖≤δ*(M*L)+ρ*((M*L^2)*Real.exp Q):=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    calc
      _≤1*‖G b-F c+F (c-b)‖:=mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
      _≤_:=by simpa using he
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ha hc)) he').trans_eq (by ring))

end YangEvenCuts
