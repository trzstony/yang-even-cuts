import YangEvenCuts.PairAffineHomogeneous
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

theorem transport_deficit_scalar (n m L g q:ℝ) (hn:0<n) (hm:1<m) (hmn:m≤n)
    (h₁:L≤(n-m+1)*g/2)
    (h₂:L≤m*q-(m-1)*g/2) :
    let D:=m*(n-m+1)/n*q-L;
    -(2*D/(n-m+1))≤g-2*m/n*q ∧ g-2*m/n*q≤2*D/(m-1) := by
  dsimp only
  have hd:0<n-m+1:=by linarith
  have hm':0<m-1:=by linarith
  constructor
  · rw [←neg_div]
    apply (div_le_iff₀ hd).mpr
    have he:(g-2*m/n*q)*(n-m+1)=g*(n-m+1)-2*(m*(n-m+1)/n*q):=by ring
    rw [he]
    linarith only [h₁]
  · apply (le_div_iff₀ hm').mpr
    have he:(g-2*m/n*q)*(m-1)=g*(m-1)-2*(m*q-m*(n-m+1)/n*q):=by field_simp; ring
    rw [he]
    linarith only [h₂]

section
variable {n m:ℕ}
theorem transport_deficit_physical (hm:1<m) (hmn:m≤n) (w:Form (2*n) 2) (hw:IsUnit w)
    (v:Form (2*n) (2*m)) :
    let g:=twoFormOccupation w (gradeEmbed v);
    let D:=pairKappa n m*‖gradeEmbed v‖^2-‖twoFormLower w (gradeEmbed v)‖^2;
    -(2*D/((n:ℝ)-m+1))≤g-2*(m:ℝ)/n*‖gradeEmbed v‖^2 ∧
    g-2*(m:ℝ)/n*‖gradeEmbed v‖^2≤2*D/((m:ℝ)-1) := by
  have hn:0<n:=by omega
  obtain ⟨h₁,h₂,_⟩:=pairAffine_homogeneous hn (by omega) hmn w hw v
  exact transport_deficit_scalar n m _ _ _ (by exact_mod_cast hn) (by exact_mod_cast hm) (by exact_mod_cast hmn) h₁ h₂
end
end YangEvenCuts
