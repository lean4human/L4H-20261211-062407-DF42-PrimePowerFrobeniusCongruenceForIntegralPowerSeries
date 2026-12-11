import Mathlib

open PowerSeries

-- Composition F(G) of formal power series, used only for inner series G whose
-- x^0 coefficient is zero (here G = x^p). Then [x^n] F(G) = sum_{j<=n} f_j [x^n] G^j.
noncomputable def hanna_comp {R : Type} [CommRing R] (F G : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), coeff j F * coeff n (G ^ j)

-- Corollary (cor:powers): for every F ∈ ℤ[[x]], prime p, r ≥ 1, k ≥ 0,
-- F(x)^(p^r k) ≡ F(x^p)^(p^(r-1) k) (mod p^r), and for k > 0 modulo p^(r + v_p(k)).
def wishpool_target_prop : Prop :=
  ∀ F : PowerSeries ℤ, ∀ p : ℕ, p.Prime → ∀ r : ℕ, 1 ≤ r → ∀ k : ℕ,
    (∀ n : ℕ, (p : ℤ) ^ r ∣
      coeff n (F ^ (p ^ r * k) - (hanna_comp F (X ^ p)) ^ (p ^ (r - 1) * k))) ∧
    (0 < k → ∀ n : ℕ, (p : ℤ) ^ (r + padicValNat p k) ∣
      coeff n (F ^ (p ^ r * k) - (hanna_comp F (X ^ p)) ^ (p ^ (r - 1) * k)))
