import YangEvenCuts.WickCommScale
import YangEvenCuts.GradeGramD
import YangEvenCuts.SpectralSeparation

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d a:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable def wickGradeMap (b:ℝ) (ξ:Reused.Fk (Fin d)) : HilbertForm (d+d) a →ₗ[ℂ] Reused.Fk (Fin d) where
  toFun v:=wickFock b (gradeEmbed (WithLp.ofLp v)) ξ
  map_add' x y:=by rw [WithLp.ofLp_add,gradeEmbed_add,map_add,LinearMap.add_apply]
  map_smul' z v:=by rw [WithLp.ofLp_smul,gradeEmbed_smul,map_smul,LinearMap.smul_apply]; rfl

theorem wickGrade_hilbert_norm (v:HilbertForm (d+d) a) :
    ‖gradeEmbed (WithLp.ofLp v)‖=‖v‖:=by
  have h:=congrArg Complex.re (gradeEmbed_hilbert_inner v v)
  rw [show (Inner.inner ℂ (gradeEmbed (WithLp.ofLp v)) (gradeEmbed (WithLp.ofLp v))).re=‖gradeEmbed (WithLp.ofLp v)‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,show (Inner.inner ℂ v v).re=‖v‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _] at h
  nlinarith [norm_nonneg (gradeEmbed (WithLp.ofLp v)),norm_nonneg v]

theorem wickPeak_inner_generic {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (A:E→ₗ[ℂ] F) (v u:E) (he:A.adjoint (A v)=(‖A v‖^2:ℝ) • v) :
    Inner.inner ℂ (A v) (A u)=((‖A v‖^2:ℝ):ℂ)*Inner.inner ℂ v u:=by
  have hh:=LinearMap.adjoint_inner_left A u (A v)
  rw [he] at hh
  change Inner.inner ℂ (((‖A v‖^2:ℝ):ℂ) • v) u=Inner.inner ℂ (A v) (A u) at hh
  rw [inner_smul_left,Complex.conj_ofReal] at hh
  exact hh.symm

theorem wickGrade_peak (b:ℝ) (ξ:Reused.Fk (Fin d)) (v₀:Form (d+d) a)
    (hv₀:‖gradeEmbed v₀‖≠0) :
    ∃ v:Form (d+d) a,‖gradeEmbed v‖=1 ∧
      (∀ u:Form (d+d) a,‖wickFock b (gradeEmbed u) ξ‖≤‖wickFock b (gradeEmbed v) ξ‖*‖gradeEmbed u‖) ∧
      ∀ u:Form (d+d) a,Inner.inner ℂ (wickFock b (gradeEmbed v) ξ) (wickFock b (gradeEmbed u) ξ)=
        ((‖wickFock b (gradeEmbed v) ξ‖^2:ℝ):ℂ)*Inner.inner ℂ (gradeEmbed v) (gradeEmbed u) := by
  let v₀':HilbertForm (d+d) a:=WithLp.toLp 2 v₀
  have hn:‖v₀'‖≠0:=by rw [←wickGrade_hilbert_norm,WithLp.ofLp_toLp]; exact hv₀
  haveI:Nontrivial (HilbertForm (d+d) a):=⟨⟨v₀',0,fun h=>hn (norm_eq_zero.mpr h)⟩⟩
  let A:=wickGradeMap (a:=a) b ξ
  obtain ⟨v,hv,he,hmax⟩:=singular_peak A
  refine ⟨WithLp.ofLp v,by rw [wickGrade_hilbert_norm,hv],?_,?_⟩
  · intro u
    have hu:=hmax (WithLp.toLp 2 u)
    change ‖wickFock b (gradeEmbed u) ξ‖≤‖wickFock b (gradeEmbed (WithLp.ofLp v)) ξ‖*‖WithLp.toLp 2 u‖ at hu
    rw [←wickGrade_hilbert_norm,WithLp.ofLp_toLp] at hu
    exact hu
  · intro u
    let U:HilbertForm (d+d) a:=WithLp.toLp 2 u
    have hh:=wickPeak_inner_generic A v U he
    have hA₁:A v=wickFock b (gradeEmbed (WithLp.ofLp v)) ξ:=rfl
    have hA₂:A U=wickFock b (gradeEmbed u) ξ:=rfl
    have hi:=gradeEmbed_hilbert_inner v U
    rw [show WithLp.ofLp U=u by rfl] at hi
    exact calc
      _ = Inner.inner ℂ (A v) (A U):=congrArg₂ (Inner.inner ℂ) hA₁.symm hA₂.symm
      _ = _:=hh
      _ = _:=by rw [hA₁,←hi]

end
end YangEvenCuts
