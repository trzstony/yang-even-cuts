import YangEvenCuts.BlockWedgeTensor
import YangEvenCuts.WeightedWedgePolynomial
import Mathlib.Analysis.SpecificLimits.Normed

namespace YangEvenCuts
open scoped BigOperators
open Filter
section
variable {d:ℕ}

def powerDim (d:ℕ) : ℕ→ℕ
  | 0=>d
  | n+1=>powerDim d n+d

theorem powerDim_eq (d n:ℕ) : powerDim d n=(n+1)*d := by
  induction n with
  | zero => simp [powerDim]
  | succ n ih => simp [powerDim,ih,Nat.add_mul]

noncomputable def fockPower (x:Reused.Fk (Fin d)) (n:ℕ) : Reused.Fk (Fin (powerDim d n)) :=
  match n with
  | 0=>x
  | n+1=>blockTensor (fockPower x n) x

def weightPower (a:Fin d→ℝ) (n:ℕ) : Fin (powerDim d n)→ℝ :=
  match n with
  | 0=>a
  | n+1=>blockWeights (weightPower a n) a

theorem fockPower_even (x:Reused.Fk (Fin d)) (hx:IsEvenFock x) (n:ℕ) : IsEvenFock (fockPower x n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact blockTensor_even _ _ ih hx

theorem weightPower_positive (a:Fin d→ℝ) (ha:∀ i,0<a i) (n:ℕ) :
    ∀ i,0<weightPower a n i := by
  induction n with
  | zero => exact ha
  | succ n ih => exact blockWeights_positive _ _ ih ha

theorem fockPower_norm_sq (x:Reused.Fk (Fin d)) (n:ℕ) :
    ‖fockPower x n‖^2=(‖x‖^2)^(n+1) := by
  induction n with
  | zero => change ‖x‖^2=(‖x‖^2)^1; rw [pow_one]
  | succ n ih =>
    change ‖blockTensor (fockPower x n) x‖^2=(‖x‖^2)^(n+1+1)
    rw [blockTensor_norm_sq,ih,pow_succ _ (n+1)]

theorem weightPower_prod (a:Fin d→ℝ) (f:ℝ→ℝ) (n:ℕ) :
    (∏ i:Fin (powerDim d n),f (weightPower a n i))=(∏ i:Fin d,f (a i))^(n+1) := by
  induction n with
  | zero => change (∏ i:Fin d,f (a i))=(∏ i:Fin d,f (a i))^1; rw [pow_one]
  | succ n ih =>
    change (∏ i:Fin (powerDim d n+d),f (blockWeights (weightPower a n) a i))=_
    rw [blockWeight_prod_univ,ih,pow_succ _ (n+1)]

theorem fockPower_weight (a:Fin d→ℝ) (x:Reused.Fk (Fin d)) (n:ℕ) :
    fockD (weightPower a n) (fockPower x n)=fockPower (fockD a x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fockD (blockWeights (weightPower a n) a) (blockTensor (fockPower x n) x)=
      blockTensor (fockPower (fockD a x) n) (fockD a x)
    rw [blockTensor_weight,ih]

theorem fockD_even (a:Fin d→ℝ) (x:Reused.Fk (Fin d)) (hx:IsEvenFock x) :
    IsEvenFock (fockD a x) := by
  intro S hS
  rw [fockD_apply,hx _ hS,mul_zero]

theorem fockPower_wedge (x y:Reused.Fk (Fin d)) (hx:IsEvenFock x) (n:ℕ) :
    wedgeFock (fockPower x n) (fockPower y n)=fockPower (wedgeFock x y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change wedgeFock (blockTensor (fockPower x n) x) (blockTensor (fockPower y n) y)=
      blockTensor (fockPower (wedgeFock x y) n) (wedgeFock x y)
    rw [blockWedge_even _ _ _ _ hx,ih]

theorem weightPower_map₂ (a b:Fin d→ℝ) (f:ℝ→ℝ→ℝ) (n:ℕ) :
    (fun i=>f (weightPower a n i) (weightPower b n i))=
      weightPower (fun i=>f (a i) (b i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      change f (blockWeights (weightPower a n) a (Fin.castAdd d j))
        (blockWeights (weightPower b n) b (Fin.castAdd d j))=
        blockWeights (weightPower (fun i=>f (a i) (b i)) n) (fun i=>f (a i) (b i)) (Fin.castAdd d j)
      simp only [blockWeights_left]
      exact congrFun ih j
    · intro j
      change f (blockWeights (weightPower a n) a (Fin.natAdd (powerDim d n) j))
        (blockWeights (weightPower b n) b (Fin.natAdd (powerDim d n) j))=
        blockWeights (weightPower (fun i=>f (a i) (b i)) n) (fun i=>f (a i) (b i)) (Fin.natAdd (powerDim d n) j)
      simp

end

theorem remove_polynomial_loss (a b c:ℝ) (ha:0≤a) (hb:0≤b) (hc:0≤c)
    (h:∀ n:ℕ,a^(n+1)≤c*((n+1:ℕ):ℝ)^2*b^(n+1)) : a≤b := by
  by_contra! hlt
  have hap:0<a:=hb.trans_lt hlt
  have hr:0≤b/a:=div_nonneg hb hap.le
  have hr':b/a<1 := (div_lt_one hap).mpr hlt
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hr').const_mul c
  have hlim' : Tendsto (fun n:ℕ=>c*(n:ℝ)^2*(b/a)^n) atTop (nhds 0) := by
    convert hlim using 1
    · funext n; ring
    · ring
  have hev := hlim'.eventually_lt_const (by norm_num : (0:ℝ)<1)
  obtain ⟨n,hn⟩:=eventually_atTop.1 hev
  have he := hn (n+1) (by omega)
  have hge : 1≤c*((n+1:ℕ):ℝ)^2*(b/a)^(n+1) := by
    rw [div_pow,← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hap _)).mpr
    simpa only [one_mul] using h n
  exact (not_lt_of_ge hge) he

end YangEvenCuts

namespace YangEvenCuts
open scoped BigOperators

theorem weightedWedge_even {d:ℕ} (u v:Fin d→ℝ) (x y:Reused.Fk (Fin d))
    (hu:∀ i,0<u i) (hv:∀ i,0<v i) (hx:IsEvenFock x) (hy:IsEvenFock y) :
    ‖wedgeFock (fockD (fun i=>weightedA (u i) (v i)) x)
      (fockD (fun i=>weightedB (u i) (v i)) y)‖^2≤
      (∏ i:Fin d,dilationG (u i))*‖x‖^2*‖y‖^2 := by
  let A:=fun i=>weightedA (u i) (v i)
  let B:=fun i=>weightedB (u i) (v i)
  let X:=fockD A x
  let Y:=fockD B y
  let G:ℝ:=∏ i:Fin d,dilationG (u i)
  have hG:0≤G:=Finset.prod_nonneg (fun i _=>(dilationG_pos (u i)).le)
  have hX:IsEvenFock X:=fockD_even A x hx
  apply remove_polynomial_loss _ _ (4*(d+1)^2) (sq_nonneg _) (by positivity) (by positivity)
  intro n
  have H:=weightedWedge_even_polynomial (weightPower u n) (weightPower v n) (fockPower x n) (fockPower y n)
    (weightPower_positive u hu n) (weightPower_positive v hv n) (fockPower_even y hy n)
  rw [weightPower_map₂ u v weightedA n,weightPower_map₂ u v weightedB n,
    fockPower_weight,fockPower_weight,fockPower_wedge X Y hX,
    fockPower_norm_sq,fockPower_norm_sq,fockPower_norm_sq,weightPower_prod u dilationG n,powerDim_eq] at H
  change (‖wedgeFock X Y‖^2) ^ (n+1)≤_ at H
  change (‖wedgeFock X Y‖^2) ^ (n+1)≤_
  apply H.trans
  simp only [mul_pow]
  have hdim' : (((n+1)*d+1:ℕ):ℝ)≤((d:ℝ)+1)*((n+1:ℕ):ℝ) := by
    push_cast
    nlinarith
  have hh: (4*((((n+1)*d+1:ℕ):ℝ)^2))≤(4*(d+1)^2:ℝ)*((n+1:ℕ):ℝ)^2 := by
    have hp:=pow_le_pow_left₀ (by positivity : 0≤((((n+1)*d+1:ℕ):ℝ))) hdim' 2
    push_cast at *
    nlinarith only [hp]
  have hcoef : 4*((↑((n+1)*d):ℝ)+1)^2≤(4*(d+1)^2:ℝ)*((n+1:ℕ):ℝ)^2 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using hh
  have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hG (n+1)))
      (pow_nonneg (sq_nonneg ‖x‖) (n+1))) (pow_nonneg (sq_nonneg ‖y‖) (n+1))
  simpa only [mul_assoc] using hbound

end YangEvenCuts
