import YangEvenCuts.TransportLayerDom
namespace YangEvenCuts
open scoped InnerProductSpace

section
variable {n b m:ℕ}
local notation "R" => particleR n b
local notation "σ" => (1-2*(b:ℝ)/n)

theorem transport_layer_norm (hb:0<b) (hbn:b<n) (hm:1<m) (hmn:m≤n)
    (w:Form (2*n) 2) (hw:IsUnit w) (δ:ℝ) (hδ:0≤δ) (hδ':δ≤1/2)
    (hκ:pairKappa n m≤(1+δ)*R)
    (ha:R/2≤(n:ℝ)-m+1) (ha':R/2≤(m:ℝ)-1)
    (hoff:|2*(b:ℝ)/n-2*(m:ℝ)/n|≤δ)
    (x:PlaneFock n) (hx:gradeProject (2*n) (2*m) x=x):
    ‖transportH w σ x‖^2≤100*transportQuad (transportE w R δ) x := by
  let P:=gradeProject (2*n) (2*m)
  let H:=transportH w σ
  let E₀:=transportE w R δ
  have hH:H.IsSymmetric:=transport_sub_symm _ _ (transport_C_symm w) (transport_real_smul_symm _ transport_one_symm _)
  have hE:E₀.IsSymmetric:=transport_sub_symm _ _ (transport_real_smul_symm _ transport_one_symm _) (transport_B_symm w R)
  have hHx:P (H x)=H x:=by
    unfold H transportH
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub,map_smul,P,hx]
    rw [transport_C_fixed w x hx]
  have hh (v:PlaneFock n) (hv:P v=v):
      0≤transportQuad E₀ v ∧ transportQuad E₀ v≤2*‖v‖^2 ∧ |transportQuad H v|≤5*transportQuad E₀ v:=by
    obtain ⟨z,hz⟩:=transport_grade_fixed_exists v hv
    rw [←hz]
    exact transport_layer_domination_quad hb hbn hm hmn w hw δ hδ hδ' hκ ha ha' hoff z
  have hd:=transport_domination_projected P H E₀ (gradeProject_symm (d:=2*n) (k:=2*m))
      hH hE (transport_gradeProject_square (d:=2*n) (k:=2*m))
      (transport_gradeProject_contract (d:=2*n) (k:=2*m)) 5 2 (by norm_num) (by norm_num)
      (fun v hv=>(hh v hv).1) (fun v hv=>(hh v hv).2.1) (fun v hv=>(hh v hv).2.2) x hx hHx
  norm_num at hd
  exact hd

theorem transport_layer_norm_from_E (hb:0<b) (hbn:b<n) (hm:1<m) (hmn:m≤n)
    (w:Form (2*n) 2) (hw:IsUnit w) (δ:ℝ) (hδ:0≤δ) (hδ':δ≤1/2)
    (hκ:pairKappa n m≤(1+δ)*R)
    (ha:R/2≤(n:ℝ)-m+1) (ha':R/2≤(m:ℝ)-1)
    (hoff:|2*(b:ℝ)/n-2*(m:ℝ)/n|≤δ)
    (x:PlaneFock n) (hx:gradeProject (2*n) (2*m) x=x)
    (a N:ℝ) (ha0:0≤a) (hN:0≤N) (hnorm:‖x‖≤N) (hE:‖transportE w R δ x‖≤a*N) :
    ‖transportH w σ x‖≤10*Real.sqrt a*N := by
  have hh:=transport_layer_norm hb hbn hm hmn w hw δ hδ hδ' hκ ha ha' hoff x hx
  have hq:transportQuad (transportE w R δ) x≤a*N^2:=by
    unfold transportQuad
    calc
      _≤‖Inner.inner ℂ x (transportE w R δ x)‖:=Complex.re_le_norm _
      _≤‖x‖*‖transportE w R δ x‖:=norm_inner_le_norm _ _
      _≤N*(a*N):=mul_le_mul hnorm hE (norm_nonneg _) hN
      _=_:=by ring
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _≤100*transportQuad (transportE w R δ) x:=hh
    _≤100*(a*N^2):=mul_le_mul_of_nonneg_left hq (by norm_num)
    _= _:=by rw [mul_pow,mul_pow,Real.sq_sqrt ha0]; ring

end
end YangEvenCuts
