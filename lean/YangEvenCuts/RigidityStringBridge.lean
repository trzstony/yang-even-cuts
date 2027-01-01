import YangEvenCuts.RigidityDeflateRate
import YangEvenCuts.RigiditySeparatedContradiction
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_stringGrade_iff (p:ℕ) (x:PlaneFock n):
    x∈stringGrade n p↔sectorGradeSupport p x:=by
  rw [stringGrade_mem]
  constructor
  · rintro ⟨u,rfl⟩ S hS
    by_contra H
    exact hS (gradeEmbed_support u S H)
  · intro hx
    refine ⟨fun I=>x I.val,?_⟩
    ext S
    rw [gradeEmbed_at]
    split_ifs with H
    · rfl
    · exact (by by_contra HH; exact H (hx S (Ne.symm HH)))

theorem rigidity_extend_short (r s t K:ℕ) (hn:n=r+s+t) (hr:0<r) (hs:4≤s)
    (hq:K*r≤s) (hfloor:(s:ℝ)/2≤((s-K*r:ℕ):ℝ))
    (hceil:(s:ℝ)/2≤(n:ℝ)-((s+r+K*r:ℕ):ℝ))
    (hsmall:((r+K*r+1:ℕ):ℝ)*8/(s:ℝ)≤1)
    (w:Fin n→ℝ) (hv:IsUnit (inversePairForm (fun i=>Real.sqrt (w i))))
    (y z:PlaneFock n) (hy:sectorGradeSupport s y) (hy1:‖y‖=1) (hz1:‖z‖=1)
    (η:ℝ) (hη:0≤η) (hη1:η≤1/2)
    (hTn:1-η≤‖stringMap (inversePairForm (fun i=>Real.sqrt (w i))) s r y‖^2)
    (hTz:1-η≤‖Inner.inner ℂ z (stringMap (inversePairForm (fun i=>Real.sqrt (w i))) s r y)‖)
    (hηsmall:(2*Real.exp 1*((K:ℝ)+1)+1)*η<1)
    (hqpower:0<normSq (twoPower (inversePairForm (fun i=>Real.sqrt (w i))) (K*r))):
    let q:=K*r
    let v:=inversePairForm (fun i=>Real.sqrt (w i))
    let L:=2*Real.exp 1*((K:ℝ)+1)*η
    (∃ y':PlaneFock n,sectorGradeSupport (s-q) y'∧‖y'‖=1∧
      ‖y-rigidityExtMap (subsetQ w q) (Real.sqrt (yang q (s-q) (r+t))) y'‖≤Real.sqrt (2*L)+Real.sqrt (2*η)+|1/stringC v q-1|)∧
    (∃ z':PlaneFock n,sectorGradeSupport (q+r+s) z'∧‖z'‖=1∧
      ‖z-star (rigidityExtMap (subsetQ w q) (Real.sqrt (yang q (r+s) (t-q)))) z'‖≤Real.sqrt (2*(L+η))+Real.sqrt (2*η)+|1/stringC v q-1|):=by
  dsimp only
  let q:=K*r
  have hyG: y∈stringGrade n s:=(rigidity_stringGrade_iff s y).mpr hy
  obtain ⟨⟨y',hy',hy'1,hyerr⟩,⟨z',hz',hz'1,hzerr⟩⟩:=stringExtend_short _ hv s r K hr hs hq hfloor hceil hsmall y z hyG hy1 hz1 η hη hη1 hTn hTz hηsmall hqpower
  refine ⟨⟨y',(rigidity_stringGrade_iff _ y').mp hy',hy'1,?_⟩,⟨z',?_,hz'1,?_⟩⟩
  · rw [norm_sub_rev,←show n-(s-q)-q=r+t by omega,rigidityExtMap_string]
    exact hyerr
  · rw [show K*r+r+s=s+r+K*r by omega]
    exact (rigidity_stringGrade_iff _ z').mp hz'
  · rw [norm_sub_rev,←show n-(r+s)-q=t-q by omega,rigidityExtMap_string,Nat.add_comm r s]
    exact hzerr

end YangEvenCuts
