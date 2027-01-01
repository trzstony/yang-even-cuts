import YangEvenCuts.RigidityDiffuseString
import YangEvenCuts.StringPartners
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidityDual_smul (a:ℂ) (z:PlaneFock n):rigidityDual (a • z)=star a • rigidityDual z:=by
  ext I
  rw [rigidityDual_apply,PiLp.smul_apply,PiLp.smul_apply,rigidityDual_apply,smul_eq_mul,smul_eq_mul]
  simp only [star_mul]
  ring

theorem rigidityDual_sub (x y:PlaneFock n):rigidityDual (x-y)=rigidityDual x-rigidityDual y:=by
  ext I
  simp only [rigidityDual_apply,PiLp.sub_apply,mul_sub,star_sub]

theorem rigidityDual_distance (x y:PlaneFock n):‖rigidityDual x-rigidityDual y‖=‖x-y‖:=by rw [←rigidityDual_sub,rigidityDual_norm]

theorem rigidity_string_ratio (v:Form (2*n) 2) (r s:ℕ) (ε:ℝ)
    (hε:0≤ε) (hε1:ε≤1/2) (hs0:0<stringC v s) (hs1:stringC v s≤1)
    (hm:1-ε≤stringC v (s+r)):
    1-2*ε≤(stringC v (s+r)/stringC v s)^2:=by
  have H:1-ε≤stringC v (s+r)/stringC v s:=by
    apply (le_div_iff₀ hs0).mpr
    exact (mul_le_of_le_one_right (show 0≤1-ε by linarith) hs1).trans hm
  nlinarith only [H,sq_nonneg (1-stringC v (s+r)/stringC v s)]

theorem rigidity_comparable_partners (r s t:ℕ) (hn:n=r+s+t) (hn2:2≤n) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (δ:ℝ) (hδ:0<δ) (hrel:δ≤(r:ℝ)/(s:ℝ)) (hlarge:1/((n:ℝ)-1)≤δ/12)
    (w:Fin n→ℝ) (hv:IsUnit (inversePairForm (fun i=>Real.sqrt (w i))))
    (Y Z:PlaneFock n) (hy:sectorGradeSupport s Y) (hz:sectorGradeSupport t Z) (hy1:‖Y‖=1) (hz1:‖Z‖=1)
    (ε:ℝ) (hε:0≤ε) (hε1:ε≤1)
    (hp:0<normSq (twoPower (inversePairForm (fun i=>Real.sqrt (w i))) s))
    (hm:0<normSq (twoPower (inversePairForm (fun i=>Real.sqrt (w i))) (s+r)))
    (he:1-ε≤(stringC (inversePairForm (fun i=>Real.sqrt (w i))) (s+r)/stringC (inversePairForm (fun i=>Real.sqrt (w i))) s)^2)
    (hTn:1-ε≤‖stringMap (inversePairForm (fun i=>Real.sqrt (w i))) s r Y‖^2)
    (hTz:1-ε≤‖Inner.inner ℂ (rigidityDual Z) (stringMap (inversePairForm (fun i=>Real.sqrt (w i))) s r Y)‖):
    let β:=1-Real.exp (-δ/12)
    (∃ ζ:ℂ,‖ζ‖=1∧‖Y-ζ • subsetQ w s‖≤Real.sqrt (10*ε/β))∧
    (∃ ζ:ℂ,‖ζ‖=1∧‖Z-ζ • rigidityDual (subsetQ w (r+s))‖≤Real.sqrt (10*ε/β)+Real.sqrt (2*ε)+ε):=by
  obtain ⟨⟨ζ,hζ,hY⟩,⟨ψ,hψ,hZ⟩⟩:=stringMap_comparable_partners _ hv hn2 r s (by omega) hrs (by omega) δ hδ hrel hlarge hp hm Y (rigidityDual Z)
    ((rigidity_stringGrade_iff s Y).mpr hy) hy1 (by rw [rigidityDual_norm,hz1]) ε hε hε1 he hTn hTz
  refine ⟨⟨ζ,hζ,hY⟩,⟨star ψ,by rwa [norm_star],?_⟩⟩
  rw [←rigidityDual_involution t Z hz,←rigidityDual_smul,rigidityDual_distance]
  rw [Nat.add_comm r s]
  exact hZ

theorem rigidity_normalized_split (r:ℕ) (X:PlaneFock n) (hx:sectorGradeSupport r X) (hx1:‖X‖=1)
    (hsmall:‖rigidityOff X‖≤1/2):
    ∃ (P:PlaneFock n) (a:ℝ),sectorPairedSupport r P∧‖P‖=1∧1/2≤a∧a≤1∧
      a^2+‖rigidityOff X‖^2=1∧X=(a:ℂ) • P+rigidityOff X:=by
  let a:=‖rigidityPaired X‖
  have H:=rigiditySplit_norm X
  rw [hx1,one_pow] at H
  have ha:1/2≤a:=by
    change (1/2:ℝ)≤‖rigidityPaired X‖
    have H2:=pow_le_pow_left₀ (norm_nonneg (rigidityOff X)) hsmall 2
    nlinarith [norm_nonneg (rigidityPaired X)]
  have ha1:a≤1:=by change ‖rigidityPaired X‖≤1; nlinarith [sq_nonneg ‖rigidityOff X‖]
  let P:=stringNormalize (rigidityPaired X)
  have hP:sectorPairedSupport r P:=by
    intro S hS
    apply rigidityPaired_support r X hx S
    intro H
    exact hS (by unfold P stringNormalize; simp [PiLp.smul_apply,H])
  refine ⟨P,a,hP,stringNormalize_unit _ (by change 0<a; linarith),ha,ha1,H,?_⟩
  rw [show (a:ℂ) • P=rigidityPaired X from stringNormalize_scale _]
  exact rigidity_split X

end YangEvenCuts
