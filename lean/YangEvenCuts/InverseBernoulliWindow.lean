import YangEvenCuts.InverseBernoulli
import YangEvenCuts.InverseProductTop
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def inverseBernoulliWindow (r:ℝ) (n:ℕ):Finset (Finset (Fin n)):=
  Finset.univ.filter (fun I=>r≤2*(I.card:ℝ) ∧ 2*(I.card:ℝ)≤3*r)

theorem inverseBernoulli_window_of_close (r:ℝ) (p:Fin n→ℝ) (hp:∀ i,0≤p i∧p i≤1)
    (x:PlaneFock n) (ζ:ℂ) (hζ:‖ζ‖=1)
    (hx:∀ S:Finset (Fin (2*n)),¬(r≤(S.card:ℝ)∧(S.card:ℝ)≤3*r)→x S=0)
    (ε:ℝ) (hclose:‖x-ζ • inversePairedProduct p‖^2≤ε):
    1-ε≤∑ I∈inverseBernoulliWindow r n,inverseBernoulliMass p I:=by
  let G:=inverseBernoulliWindow r n
  let B:=Gᶜ
  let y:=x-ζ • inversePairedProduct p
  have hB (I:Finset (Fin n)) (hi:I∈B):inverseBernoulliMass p I=‖y (pairCoords I)‖^2:=by
    have hnot:¬(r≤2*(I.card:ℝ)∧2*(I.card:ℝ)≤3*r):=by
      have H:=Finset.mem_compl.mp hi
      simpa [G,inverseBernoulliWindow] using H
    have hx0:x (pairCoords I)=0:=hx _ (by rw [pairCoords_card]; push_cast; exact hnot)
    change _=‖x (pairCoords I)-ζ*inversePairedProduct p (pairCoords I)‖^2
    rw [hx0,zero_sub,norm_neg,norm_mul,hζ,one_mul,inversePairedProduct_at,Complex.norm_real,Real.norm_eq_abs,sq_abs,inversePairedCoeff_sq p hp]
    rfl
  have he:∑ I∈B,inverseBernoulliMass p I≤ε:=by
    calc
      _=∑ I∈B,‖y (pairCoords I)‖^2:=Finset.sum_congr rfl hB
      _=∑ S∈B.image pairCoords,‖y S‖^2:=by rw [Finset.sum_image]; intro _ _ _ _ h; exact pairCoords_injective n h
      _≤∑ S:Finset (Fin (2*n)),‖y S‖^2:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
      _=‖y‖^2:=(EuclideanSpace.norm_sq_eq y).symm
      _≤ε:=hclose
  have H:=Finset.sum_add_sum_compl G (inverseBernoulliMass p)
  rw [inverseBernoulli_sum p] at H
  change (∑ I∈G,inverseBernoulliMass p I)+(∑ I∈B,inverseBernoulliMass p I)=1 at H
  linarith only [H,he]

theorem inverseBernoulli_mean_comparable (r:ℝ) (hr:1≤r) (p:Fin n→ℝ) (hp:∀ i,0≤p i∧p i≤1)
    (hmass:1/2≤∑ I∈inverseBernoulliWindow r n,inverseBernoulliMass p I):
    let μ:=∑ i:Fin n,p i
    r/4≤μ ∧ μ≤8*r:=by
  let G:=inverseBernoulliWindow r n
  let μ:=∑ i:Fin n,p i
  have hμ:0≤μ:=Finset.sum_nonneg (fun i _=>(hp i).1)
  have hmass':1/2≤∑ I∈G,inverseBernoulliMass p I:=hmass
  have hmean:=inverseBernoulli_mean p
  have hvar:=inverseBernoulli_variance p
  change ∑ I:Finset (Fin n),inverseBernoulliMass p I*((I.card:ℝ)-μ)^2=∑ i:Fin n,p i*(1-p i) at hvar
  have hv:∑ i:Fin n,p i*(1-p i)≤μ:=Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (hp i).1 (by linarith [(hp i).1]))
  have hlow:r/4≤μ:=by
    calc
      _≤(r/2)*(∑ I∈G,inverseBernoulliMass p I):=by nlinarith only [mul_le_mul_of_nonneg_left hmass' (show 0≤r/2 by linarith)]
      _≤∑ I∈G,inverseBernoulliMass p I*(I.card:ℝ):=by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro I hi
        have hh: r≤2*(I.card:ℝ):=(Finset.mem_filter.mp hi).2.1
        nlinarith only [mul_le_mul_of_nonneg_right (show r/2≤(I.card:ℝ) by linarith) (inverseBernoulli_nonneg p hp I)]
      _≤∑ I:Finset (Fin n),inverseBernoulliMass p I*(I.card:ℝ):=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun I _ _=>mul_nonneg (inverseBernoulli_nonneg p hp I) (Nat.cast_nonneg _))
      _=μ:=hmean
  refine ⟨hlow,?_⟩
  by_contra! H
  have hμpos:0<μ:=by linarith
  have hvarlo:μ^2/8≤∑ I:Finset (Fin n),inverseBernoulliMass p I*((I.card:ℝ)-μ)^2:=by
    calc
      _≤(μ^2/4)*(∑ I∈G,inverseBernoulliMass p I):=by nlinarith only [mul_le_mul_of_nonneg_left hmass' (show 0≤μ^2/4 by positivity)]
      _≤∑ I∈G,inverseBernoulliMass p I*((I.card:ℝ)-μ)^2:=by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro I hi
        have hh:2*(I.card:ℝ)≤3*r:=(Finset.mem_filter.mp hi).2.2
        have hge:μ/2≤μ-(I.card:ℝ):=by linarith
        have hsq:=pow_le_pow_left₀ (show 0≤μ/2 by positivity) hge 2
        have he:μ^2/4≤((I.card:ℝ)-μ)^2:=by nlinarith only [hsq]
        nlinarith only [mul_le_mul_of_nonneg_left he (inverseBernoulli_nonneg p hp I)]
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun I _ _=>mul_nonneg (inverseBernoulli_nonneg p hp I) (sq_nonneg _))
  rw [hvar] at hvarlo
  have hμ8:μ≤8:=by
    have hh:=hvarlo.trans hv
    by_contra! H'
    have hprod:=mul_pos hμpos (show 0<μ-8 by linarith)
    nlinarith only [hh,hprod]
  linarith

end YangEvenCuts
