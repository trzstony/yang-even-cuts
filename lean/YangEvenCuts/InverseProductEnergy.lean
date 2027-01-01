import YangEvenCuts.InverseProductLocal
import YangEvenCuts.InverseMatrixEnergy
import YangEvenCuts.InverseProductGap
namespace YangEvenCuts
open scoped BigOperators Matrix InnerProductSpace
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverseTensor_gram_diag {ι:Type*} [Fintype ι] [DecidableEq ι]
    (M U:Fin n→Matrix ι ι ℂ) (v:Fin n→ι→ℝ)
    (h:∀ i,(U i).conjTranspose*((M i).conjTranspose*M i)*U i=Matrix.diagonal (fun k=>(v i k:ℂ))):
    (inverseTensorMatrix U).conjTranspose*((inverseTensorMatrix M).conjTranspose*inverseTensorMatrix M)*inverseTensorMatrix U=
      Matrix.diagonal (fun k=>((∏ i:Fin n,v i (k i):ℝ):ℂ)):=by
  have H:=inverseTensorMatrix_diagonalize (fun i=>(M i).conjTranspose*M i) U (fun i k=>(v i k:ℂ)) h
  have he:(fun k:Fin n→ι=>∏ i:Fin n,(v i (k i):ℂ))=(fun k=> ((∏ i:Fin n,v i (k i):ℝ):ℂ)):=by
    funext k
    exact (map_prod Complex.ofRealHom (fun i:Fin n=>v i (k i)) Finset.univ).symm
  rw [inverseTensorMatrix_star M,inverseTensorMatrix_mul,H,he]

theorem inverseProduct_actual_energy (a b c:ℝ) (p:Fin n→ℝ) (x:PlaneFock n)
    (ha:0<a) (hab:a≤b) (hbc:b≤c) (hs:a+b+c=1) (hp:∀ i,0≤p i∧p i≤1):
    let U:=inverseTensorMatrix (fun i=>inverseProductBasis a b c (p i))
    let y:=Matrix.toEuclideanLin U.conjTranspose (inverseProductCoord x)
    let u:=fractionU a b c
    let w:=fractionU₂ b a c
    ‖y‖=‖x‖ ∧ Matrix.toEuclideanLin U y=inverseProductCoord x ∧
      (inverseL u w (inversePairedProduct p) x)^2=
        ∑ k,inverseProductEigenvalue (fun i=>inverseProductValues a b c (p i)) k*‖y k‖^2:=by
  let U:=inverseTensorMatrix (fun i:Fin n=>inverseProductBasis a b c (p i))
  let M:=inverseTensorMatrix (fun i:Fin n=>inverseProductLocalMap a b c (p i))
  let y:=Matrix.toEuclideanLin U.conjTranspose (inverseProductCoord x)
  let u:=fractionU a b c
  let w:=fractionU₂ b a c
  have hU:U.conjTranspose*U=1:=inverseTensorMatrix_unitary _ (fun i=>inverseProductBasis_unitary a b c (p i))
  have hD:U.conjTranspose*(M.conjTranspose*M)*U=Matrix.diagonal (fun k=>(inverseProductEigenvalue (fun i=>inverseProductValues a b c (p i)) k:ℂ)):=by
    exact inverseTensor_gram_diag (fun i:Fin n=>inverseProductLocalMap a b c (p i))
      (fun i:Fin n=>inverseProductBasis a b c (p i))
      (fun i=>inverseProductValues a b c (p i))
      (fun i=>inverseProductLocal_diag a b c (p i) ha hab hbc hs (hp i).1 (hp i).2)
  obtain ⟨hyn,hy,hE⟩:=inverseMatrix_diag_energy M U (inverseProductEigenvalue (fun i=>inverseProductValues a b c (p i))) hU hD (inverseProductCoord x)
  change ‖y‖=‖inverseProductCoord x‖ at hyn
  refine ⟨hyn.trans (inverseProductCoord_norm x),hy,?_⟩
  unfold inverseL
  rw [inverseProductCoord_scaled _ _ _ (dilationG_pos _) p x]
  exact hE

theorem inverseProduct_actual_gap (a b c:ℝ) (p:Fin n→ℝ) (x:PlaneFock n) (hn:‖x‖=1)
    (ha:0<a) (hab:a≤b) (hbc:b≤c) (hs:a+b+c=1) (hp:∀ i,0≤p i∧p i≤1)
    (ε:ℝ) (hε:0≤ε) (hε1:ε<1/13)
    (hnear:1-ε≤(inverseL (fractionU a b c) (fractionU₂ b a c) (inversePairedProduct p) x)^2):
    let U:=inverseTensorMatrix (fun i=>inverseProductBasis a b c (p i))
    let y:=Matrix.toEuclideanLin U.conjTranspose (inverseProductCoord x)
    (∀ i,12/13< inverseProductValues a b c (p i) 0) ∧
    (1/13)*(1-‖y (fun _=>0)‖^2)≤ε ∧
    (a/b)/4*(∑ i:Fin n,(p i-b)^2)≤ε/(1-ε):=by
  let U:=inverseTensorMatrix (fun i:Fin n=>inverseProductBasis a b c (p i))
  let y:=Matrix.toEuclideanLin U.conjTranspose (inverseProductCoord x)
  have henergy:=inverseProduct_actual_energy a b c p x ha hab hbc hs hp
  dsimp only at henergy
  obtain ⟨hyn,hy,hE⟩:=henergy
  change ‖y‖=‖x‖ at hyn
  rw [hn] at hyn
  have hm1:∑ k:Fin n→Fin 4,‖y k‖^2=1:=by rw [←EuclideanSpace.norm_sq_eq,hyn,one_pow]
  have hv (i:Fin n):=(inverseProductValues_bounds a b c (p i) ha hab hbc hs (hp i).1 (hp i).2)
  change (inverseL (fractionU a b c) (fractionU₂ b a c) (inversePairedProduct p) x)^2=
        ∑ k,inverseProductEigenvalue (fun i=>inverseProductValues a b c (p i)) k*‖y k‖^2 at hE
  obtain ⟨htop,hP,hgap,hlog⟩:=inverseProduct_gap (fun i=>inverseProductValues a b c (p i)) (fun k=>‖y k‖^2)
    (12/13) ε (by norm_num) (by norm_num) hε (by linarith) (fun i=>(hv i).1) (fun i=>(hv i).2.1)
    (fun _=>sq_nonneg _) hm1 (by rwa [←hE])
  refine ⟨htop,?_,?_⟩
  · rw [←hE] at hgap
    linarith only [hgap,hnear]
  · rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun i _=>(hv i).2.2)).trans hlog

end YangEvenCuts
