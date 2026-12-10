import Mathlib

def q95Partitions (n b : ℕ) : Type :=
  {p : Finpartition (Finset.univ : Finset (Fin n)) // p.parts.card = b}

def q95OddPartitions (m r : ℕ) : Type :=
  {p : q95Partitions (m + 2 * r) (2 * r) //
    ∀ block ∈ p.val.parts, Odd block.card}

def q95SignedPairs (m r : ℕ) : Type :=
  Σ k : Fin (m + 1),
    q95Partitions (k.val + r) r × q95Partitions (m - k.val + r) r × (Fin m → Bool)

def q95Sign {m r : ℕ} (x : q95SignedPairs m r) : ℤ :=
  (-1 : ℤ) ^ x.1.val

def wishpool_target_prop : Prop :=
  ∀ m r : ℕ, ∃ involution : q95SignedPairs m r → q95SignedPairs m r,
    Function.Involutive involution ∧
    (∀ x, involution x ≠ x → q95Sign (involution x) = -(q95Sign x)) ∧
    (∀ x, involution x = x → q95Sign x = 1) ∧
    Nonempty (q95OddPartitions m r ≃ {x : q95SignedPairs m r // involution x = x})
