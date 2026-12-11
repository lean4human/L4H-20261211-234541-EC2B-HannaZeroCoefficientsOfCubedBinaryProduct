import Mathlib

def wishpool_target_prop : Prop :=
  ∀ A : PowerSeries ℤ,
    PowerSeries.constantCoeff A = 1 →
    A = (1 - PowerSeries.X) ^ 3 * A.subst (PowerSeries.X ^ 2) →
    ∀ n : ℕ, PowerSeries.coeff n A = 0 ↔
      ∃ indices : Finset ℕ,
        indices.Nonempty ∧ n + 1 = 3 * Finset.sum indices (fun j => (4 : ℕ) ^ j)
