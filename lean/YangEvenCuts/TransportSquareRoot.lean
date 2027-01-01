import YangEvenCuts.TransportPolarBase
import YangEvenCuts.SpectralBlockIterate
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Rectangular square-root transfer, including a target block with kernel. -/
theorem transport_square_root_transfer (L:EndOp F) (D:EndOp E) (T:E→ₗ[ℂ] F)
    (b M:ℝ) (hb:0<b) (hM:0≤M)
    (hL:∀ y,0≤(Inner.inner ℂ y (L y)).re)
    (hD:∀ x,b*‖x‖^2≤(Inner.inner ℂ x (D x)).re)
    (hres:∀ x,‖(L^2) (T x)-T ((D^2) x)‖≤M*‖x‖) (x:E):
    ‖L (T x)-T (D x)‖≤M/b*‖x‖ := by
  by_cases hs:Subsingleton E
  · letI := hs
    have hx:x=0:=Subsingleton.elim _ _
    subst x
    simp
  letI : Nontrivial E := not_subsingleton_iff_nontrivial.mp hs
  let X:=L.comp T-T.comp D
  have he (v:E):L (X v)+X (D v)=(L^2) (T v)-T ((D^2) v):=by
    simp only [X,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,pow_two,mul_apply_eq_comp]
    abel
  have hh:=sum_sylvester_bound L D X 0 b M (by simpa using hb) hM (by simpa using hL) hD
    (fun v=>by rw [he]; exact hres v) x
  simpa [X] using hh
end
end YangEvenCuts
