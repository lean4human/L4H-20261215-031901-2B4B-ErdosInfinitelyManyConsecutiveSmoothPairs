import Mathlib

def erdos928PrintedEvent (a b : ℝ) (n : ℕ) : Prop :=
  (n.maxPrimeFac : ℝ) < (n : ℝ) ^ a ∧
    ((n + 1).maxPrimeFac : ℝ) < (n : ℝ) ^ b

def wishpool_target_prop : Prop :=
    ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ N : ℕ, ∃ n : ℕ, 2 ≤ n ∧ N < n ∧ erdos928PrintedEvent a b n
