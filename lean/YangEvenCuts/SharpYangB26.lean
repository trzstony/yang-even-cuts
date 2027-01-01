import YangEvenCuts.SharpYangDensityAttainment
import YangEvenCuts.FlatCounting
namespace YangEvenCuts
open scoped BigOperators ComplexOrder Matrix
set_option maxHeartbeats 900000

noncomputable def B26Value (a b c:ℕ):ℝ:=
  ((a+b).choose a:ℝ)*((a+c).choose a:ℝ)/((a+b+c).choose a:ℝ)

theorem yang_eq_B26Value (a b c:ℕ):yang a b c=B26Value a b c:=by
  unfold B26Value yang
  rw [choose_real_factorial (by omega:a≤a+b),choose_real_factorial (by omega:a≤a+c),choose_real_factorial (by omega:a≤a+b+c),
    show a+b-a=b by omega,show a+c-a=c by omega,show a+b+c-a=b+c by omega,show c+a=a+c by omega]
  field_simp
  <;> ring

/-- Physical formulation of Corollary 1.2: a=k, b=h-k, c=m-h,
M=2(a+b+c), N=2a+2b and K=2a. The physical reduction is exactly the
binomial-rescaled partial trace in the antisymmetric tensor realization.
All eigenvalues are bounded and a paired pure density has an eigenvalue
equal to the bound, hence its largest eigenvalue equals the bound. -/
theorem sharp_yang_B26 (C:ℝ) (hC:0<C):
    ∃ N₀:ℕ,1≤N₀∧∀ a b c:ℕ,SharpYangRange C N₀ a b c→
    2≤a→0<b→0<c→
      (∀ (ρ:Matrix (DetIndex (2*(a+b+c)) (2*a+2*b)) (DetIndex (2*(a+b+c)) (2*a+2*b)) ℂ)
        (hp:ρ.PosSemidef) (ht:ρ.trace=1),
        let γ:Matrix (TensorIndex (2*(a+b+c)) (2*a)) (TensorIndex (2*(a+b+c)) (2*a)) ℂ:=physicalCut ρ
        γ.PosSemidef ∧ γ.trace.re=(2*a+2*b).choose (2*a)∧
        ∀ j:TensorIndex (2*(a+b+c)) (2*a),
          ((physicalCut_positive_trace (k:=2*a) (l:=2*b) ρ hp ht).1.isHermitian.eigenvalues j)≤B26Value a b c) ∧
      (∀ e:Frame (2*(a+b+c)),
        let ψ:=rigidityPairedState a b c e
        let ρ:=Matrix.vecMulVec ψ (star ψ)
        ∃ j:TensorIndex (2*(a+b+c)) (2*a),
          ((physicalCut_positive_trace (k:=2*a) (l:=2*b) ρ (density_rankOne_unit ψ (rigidityPairedState_unit a b c e)).1
            (density_rankOne_unit ψ (rigidityPairedState_unit a b c e)).2).1.isHermitian.eigenvalues j)=B26Value a b c):=by
  obtain ⟨N,hN,H⟩:=sharp_yang_wedge_all_permutations C hC
  refine ⟨N,hN,?_⟩
  intro a b c h ha hb hc
  have H' := (H a b c h).1
  have hB:∀ x:Form (2*(a+b+c)) (2*a),∀ y:Form (2*(a+b+c)) (2*b),IsUnit x→IsUnit y→normSq (wedge x y)≤yang a b c:=
    fun x y hx hy=>(H' x y hx hy).1
  constructor
  · intro ρ hp ht
    dsimp only
    obtain ⟨hpos,htrace⟩:=physicalCut_positive_trace (k:=2*a) (l:=2*b) ρ hp ht
    refine ⟨hpos,htrace,?_⟩
    intro j
    rw [←yang_eq_B26Value]
    exact physical_eigenvalues_bound_of_wedge (by omega) (yang_pos _ _ _).le hB ρ hp ht j
  · intro e
    dsimp only
    have hW: normSq (wedge (Q (flatTwoForm e) a) (Q (flatTwoForm e) b))=yang a b c:=
      (H' _ _ (rigidityFlatUnit e a (by omega)) (rigidityFlatUnit e b (by omega))).2.mpr
        ⟨e,1,1,by norm_num,by norm_num,fun I=>by simp,fun J=>by simp⟩
    rw [←yang_eq_B26Value]
    exact rigidityPairedState_physical_attains a b c e hB hW

#print axioms sharp_yang_B26
#print axioms sharp_yang_wedge_all_permutations

end YangEvenCuts
