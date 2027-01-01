import YangEvenCuts.BlockDiagonalD
import YangEvenCuts.GradeGramExpNorm
import YangEvenCuts.RealSpectralCoordinates

/-! Diagonalize the actual direct-sum Gram D in real coordinates.
The actual exponentials are diagonal in that very eigenbasis. -/
namespace YangEvenCuts
open scoped InnerProductSpace Matrix
noncomputable local instance realHilbertHD (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteHilbertHD (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)
section
variable {r s t:ℕ}
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)
local notation "H" => RealThreeSum X Y Z

noncomputable def directGramD (w:Form d 2) (R₁ R₂ R₃:ℝ) : H→ₗ[ℝ] H :=
  blockDiag3 (gradeGramD w R₁) (gradeGramD w R₂) (gradeGramD w R₃)

noncomputable def directGramExp (w:Form d 2) (R₁ R₂ R₃ u:ℝ) : H→ₗ[ℝ] H :=
  blockDiag3 (gradeGramExp w R₁ u) (gradeGramExp w R₂ u) (gradeGramExp w R₃ u)

theorem directGramD_symmetric (w:Form d 2) (R₁ R₂ R₃:ℝ) :
    (directGramD (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃).IsSymmetric :=
  blockDiag3_symmetric _ _ _ (gradeGramD_symmetric _ _) (gradeGramD_symmetric _ _) (gradeGramD_symmetric _ _)

theorem directGramExp_symmetric (w:Form d 2) (R₁ R₂ R₃ u:ℝ) :
    (directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ u).IsSymmetric :=
  blockDiag3_symmetric _ _ _ (gradeSpectral_symmetric _ _) (gradeSpectral_symmetric _ _) (gradeSpectral_symmetric _ _)

noncomputable def directGramBasis (w:Form d 2) (R₁ R₂ R₃:ℝ) :
    OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H :=
  (directGramD_symmetric (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃).eigenvectorBasis rfl

noncomputable def directGramRates (w:Form d 2) (R₁ R₂ R₃:ℝ) :
    Fin (Module.finrank ℝ H)→ℝ :=
  (directGramD_symmetric (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃).eigenvalues rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem directGramExp_eigen (w:Form d 2) (R₁ R₂ R₃ u a:ℝ) (p:H)
    (h:directGramD w R₁ R₂ R₃ p=a • p) :
    directGramExp w R₁ R₂ R₃ u p=Real.exp (u*a) • p := by
  obtain ⟨ha,hb,hc⟩ := blockDiag3_eigen_components (gradeGramD w R₁) (gradeGramD w R₂) (gradeGramD w R₃) p a h
  exact blockDiag3_eigen_from_components _ _ _ _ _
    (gradeGramD_exp_eigen _ _ _ _ _ ha) (gradeGramD_exp_eigen _ _ _ _ _ hb) (gradeGramD_exp_eigen _ _ _ _ _ hc)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem directGramExp_basis_action (w:Form d 2) (R₁ R₂ R₃ u:ℝ)
    (i:Fin (Module.finrank ℝ H)) :
    directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ u
      (directGramBasis (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ i)=
    Real.exp (u*directGramRates (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ i) •
      directGramBasis (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ i := by
  apply directGramExp_eigen
  exact (directGramD_symmetric (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃).apply_eigenvectorBasis rfl i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem directGramExp_matrix (w:Form d 2) (R₁ R₂ R₃ u:ℝ) :
    realMatrix (directGramBasis (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃) (directGramExp w R₁ R₂ R₃ u)=
      Matrix.diagonal (fun i => Real.exp (u*directGramRates (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ i)) := by
  apply realMatrix_diagonal
  intro i
  apply directGramExp_eigen
  exact (directGramD_symmetric (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃).apply_eigenvectorBasis rfl i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem directGramExp_norm (w:Form d 2) (R₁ R₂ R₃ u:ℝ)
    (hR₁:0<R₁) (hR₂:0<R₂) (hR₃:0<R₃) (p:H) :
    ‖directGramExp w R₁ R₂ R₃ (u/2) p‖^2=
      embedWeightNorm (gradeExpWeight w u R₁) (gradeExpWeight w u R₂) (gradeExpWeight w u R₃) p := by
  unfold directGramExp
  rw [blockDiag3_norm_sq,gradeGramExp_half_norm _ _ _ hR₁,gradeGramExp_half_norm _ _ _ hR₂,
    gradeGramExp_half_norm _ _ _ hR₃]
  rfl

end
end YangEvenCuts
