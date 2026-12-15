import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 2 → n ≠ 4 →
    ∃ e : Fin (n + 1) ≃ Fin (n + 1), e 0 = 0 ∧ e (Fin.last n) = Fin.last n ∧
      ∀ i : Fin (n + 1),
        Nat.gcd ((e i : ℕ) + (e (finRotate (n + 1) i) : ℕ)) (2 * n - 1) = 1 ∧
        Nat.gcd ((e i : ℕ) + (e (finRotate (n + 1) i) : ℕ)) (2 * n + 1) = 1
