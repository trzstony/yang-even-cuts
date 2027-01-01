# Mathematical change from v2 to v3

The new theorem has **one absolute lower threshold** on the smallest half-degree (r). The prior hypothesis (s le C_0r^2) is not present, so neither (s) nor (t) has an upper-growth restriction.

The substantive proof change occurs in the high-order Wick induction. Put (p=2r), (q=2s). The number of Wick letters, induction orders, error rates and stable class levels now depend only on (p), while the natural operator scale (T_a) still depends on (q). The formalization checks that:

1. The crude bound on all inputs of ordinary degree at most (2q) is ((100J)^a q^{\lfloor a/2\rfloor/2}). The weighted Euler proof is used for even degrees; the actual odd contraction-expansion estimate is used for odd degrees.
2. For every lower coefficient degree (h\le a\le 2J), dividing this bound at degree (h) by (T_a) removes every positive power of (q), and yields a bound (p^{3J}). This is why repeated commutators and products remain uniformly controllable.
3. The exponential test parameter is proportional to (\sqrt{p/q}/\log(p+2)); the resulting test and class bounds are independent of the upper growth of (q). The stable classes separate their (q)-centered ordinary-degree support from (p)-dependent exponential tolerances.
4. The inverse product and concentration errors are relative to (\sqrt q), with a decaying (p)-factor. This yields the full primitive bound with (J=\lfloor p^{1/1000}\rfloor) and (\tau=\max(1/2,\sqrt\mu,\mu)+p^{-1/100}).

The absolute neighbor comparison then iterates without a quadratic constraint. The later equality argument and physical reduction remain the same actual mathematical constructions, with the previous bounded-growth premise removed from the quantified sequence and maximizing-input endpoint chain.

The new explicit plane coefficient bound, lattice density summability, primitive localization scale and normalized (kappa)-ratio each have a separately named checked theorem. `PAPER-CROSSWALK.md` describes those names and the exact manuscript correspondence.
