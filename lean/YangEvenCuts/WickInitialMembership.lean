import YangEvenCuts.WickInitialTests
import YangEvenCuts.WickInitialScale

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickTestClass_grade_initial (q J m j:ℕ) (hq:2≤q) (hJ:1≤J) (hj:j≤J)
    (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (Tests:Set (WickOp d)) (y:HilbertForm d q) (hy:‖y‖=1)
    (htest:∀ Q∈Tests,‖Q (gradeEmbed (WithLp.ofLp y))‖≤(q:ℝ)^2) :
    WickTestClass q J m j Tests (gradeEmbed (WithLp.ofLp y)) := by
  have hn:‖gradeEmbed (WithLp.ofLp y)‖=1:=by
    have hs:‖gradeEmbed (WithLp.ofLp y)‖^2=1:=by
      rw [gradeEmbed_norm,←hilbertForm_normSq,hy,one_pow]
    exact le_antisymm (le_of_sq_le_sq (by simpa using hs.le) (by norm_num))
      (le_of_sq_le_sq (by simpa using hs.ge) (norm_nonneg _))
  refine ⟨hn,?_,?_,?_⟩
  · intro S hS
    exact gradeEmbed_support _ _ (by omega)
  · intro S hS
    exact gradeEmbed_support _ _ (by omega)
  · intro Q hQ
    exact (htest Q hQ).trans (wickInitial_class_level hq hJ hj hlarge)

end
end YangEvenCuts
