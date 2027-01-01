import YangEvenCuts.StringWalk
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem stringMap_concat (v:Form (2*n) 2) (p k l:ℕ):
    stringMap v p (k+l)=stringMap v (p+k) l*stringMap v p k:=by
  induction l with
  | zero=>simp [stringMap]
  | succ l ih=>
    rw [←Nat.add_assoc,stringMap,stringMap,ih,mul_assoc,Nat.add_assoc]

theorem stringMap_first (v:Form (2*n) 2) (p k:ℕ):
    stringMap v p (k+1)=stringMap v (p+1) k*stringStep v p:=by
  have H:=stringMap_concat v p 1 k
  rw [show 1+k=k+1 by omega,show stringMap v p 1=stringStep v p by simp [stringMap]] at H
  exact H

theorem stringForward_walk (v:Form (2*n) 2) (p k:ℕ):
    stringWalkProduct (fun i=>stringStep v (p+i)) k=stringMap v p k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [stringWalkProduct,stringMap,ih]

theorem stringBackward_walk (v:Form (2*n) 2) (p k:ℕ) (hk:k≤p):
    stringWalkProduct (fun i=>stringReverseStep v (p-(i+1))) k=star (stringMap v (p-k) k):=by
  induction k with
  | zero=>simp [stringWalkProduct,stringMap]
  | succ k ih=>
    rw [stringWalkProduct,ih (by omega),stringMap_first,star_mul,stringReverseStep]
    rw [show p-(k+1)+1=p-k by omega]

theorem string_mutual_actual (v:Form (2*n) 2) (hv:IsUnit v) (p:ℕ) (s:ℝ) (hs:4≤s)
    (hp:s/2≤(p:ℝ)) (ht:s/2≤(n:ℝ)-p) (x:PlaneFock n) (hx:x∈stringGrade n p) (hx1:‖x‖=1):
    let Lp:=1-‖stringStep v p x‖^2
    let Lm:=1-‖stringReverseStep v (p-1) x‖^2
    Lp≤(1+8/s)*Lm∧Lm≤(1+8/s)*Lp:=by
  have hp':1<p:=by
    have H:(1:ℝ)<p:=by linarith
    exact_mod_cast H
  have ht':p+1<n:=by
    have H:((p+1:ℕ):ℝ)<n:=by push_cast; linarith
    exact_mod_cast H
  have H:=stringLoss_step_compare v hv p hp' ht' x hx hx1
  let Lm:=1-‖stringReverseStep v (p-1) x‖^2
  let Lp:=1-‖stringStep v p x‖^2
  have hf:0≤Lp:=by
    have H:=stringStep_contraction_grade v hv p (by omega) x hx
    rw [hx1] at H
    unfold Lp
    nlinarith [norm_nonneg (stringStep v p x)]
  have hm:0≤Lm:=by
    have hx':x∈stringGrade n (p-1+1):=by rwa [show p-1+1=p by omega]
    have H:=stringReverseStep_contraction v hv (p-1) (by omega) x hx'
    rw [hx1] at H
    unfold Lm
    nlinarith [norm_nonneg (stringReverseStep v (p-1) x)]
  exact stringInterval_mutual_loss s (p:ℝ) ((n:ℝ)-p) Lm Lp hs hp ht hm hf H.1 H.2

theorem stringForward_extend (v:Form (2*n) 2) (hv:IsUnit v) (p m:ℕ) (s ε:ℝ)
    (hs:4≤s) (hp:s/2≤(p:ℝ)) (ht:s/2≤(n:ℝ)-(p+m:ℕ))
    (hε:0≤ε) (hsmall:(1+8/s)^m*ε<1)
    (u:PlaneFock n) (hu:u∈stringGrade n p) (hu1:‖u‖=1)
    (h0:1-‖stringStep v p u‖^2≤ε):
    0<‖stringMap v p m u‖∧1-‖stringMap v p m u‖^2≤(m:ℝ)*(1+8/s)^m*ε:=by
  have hpn:p+m<n:=by
    have H:((p+m:ℕ):ℝ)<n:=by linarith
    exact_mod_cast H
  have HC:1≤1+8/s:=by
    have H:0≤8/s:=by positivity
    linarith
  have H:=stringWalk_norm_loss (fun i=>stringStep v (p+i)) (fun i=>stringGrade n (p+i)) u
    (by simpa using hu) hu1 m
    (by intro i hi x hx; rw [←Nat.add_assoc]; exact stringStep_grade v (p+i) x hx)
    (by intro i hi x hx; exact stringStep_contraction_grade v hv (p+i) (by omega) x hx)
    (1+8/s) ε HC hε hsmall (by simpa using h0) ?_
  · unfold stringWalkNorm at H
    rw [stringForward_walk] at H
    exact H
  · intro i hi x hx hx1
    have h1:s/2≤((p+(i+1):ℕ):ℝ):=by push_cast; linarith
    have h2:s/2≤(n:ℝ)-((p+(i+1):ℕ):ℝ):=by
      have H:((p+(i+1):ℕ):ℝ)≤((p+m:ℕ):ℝ):=by exact_mod_cast (show p+(i+1)≤p+m by omega)
      linarith
    have HH:=(string_mutual_actual v hv (p+(i+1)) s hs h1 h2 x hx hx1).1
    rw [show p+(i+1)-1=p+i by omega] at HH
    exact HH

theorem stringBackward_extend (v:Form (2*n) 2) (hv:IsUnit v) (p m:ℕ) (s ε:ℝ)
    (hs:4≤s) (hm:m≤p) (hp:s/2≤((p-m:ℕ):ℝ)) (ht:s/2≤(n:ℝ)-p)
    (hε:0≤ε) (hsmall:(1+8/s)^m*ε<1)
    (u:PlaneFock n) (hu:u∈stringGrade n p) (hu1:‖u‖=1)
    (h0:1-‖stringReverseStep v (p-1) u‖^2≤ε):
    0<‖star (stringMap v (p-m) m) u‖∧1-‖star (stringMap v (p-m) m) u‖^2≤(m:ℝ)*(1+8/s)^m*ε:=by
  have hpn:p<n:=by
    have H:(p:ℝ)<n:=by linarith
    exact_mod_cast H
  have HC:1≤1+8/s:=by
    have H:0≤8/s:=by positivity
    linarith
  have H:=stringWalk_norm_loss (fun i=>stringReverseStep v (p-(i+1))) (fun i=>stringGrade n (p-i)) u
    (by simpa using hu) hu1 m
    (by
      intro i hi x hx
      have hx':x∈stringGrade n (p-(i+1)+1):=by rwa [show p-(i+1)+1=p-i by omega]
      exact stringReverseStep_grade v _ x hx')
    (by
      intro i hi x hx
      have hx':x∈stringGrade n (p-(i+1)+1):=by rwa [show p-(i+1)+1=p-i by omega]
      exact stringReverseStep_contraction v hv _ (by omega) x hx')
    (1+8/s) ε HC hε hsmall (by simpa using h0) ?_
  · unfold stringWalkNorm at H
    rw [stringBackward_walk v p m hm] at H
    exact H
  · intro i hi x hx hx1
    have h1:s/2≤((p-(i+1):ℕ):ℝ):=by
      have H:((p-m:ℕ):ℝ)≤((p-(i+1):ℕ):ℝ):=by exact_mod_cast (show p-m≤p-(i+1) by omega)
      linarith
    have h2:s/2≤(n:ℝ)-((p-(i+1):ℕ):ℝ):=by
      have H:((p-(i+1):ℕ):ℝ)≤p:=by exact_mod_cast (Nat.sub_le p (i+1))
      linarith
    have HH:=(string_mutual_actual v hv (p-(i+1)) s hs h1 h2 x hx hx1).2
    rw [show p-(i+1)-1=p-(i+1+1) by omega] at HH
    unfold stringReverseStep at *
    rw [←LinearMap.star_eq_adjoint,star_star] 
    exact HH

end YangEvenCuts
