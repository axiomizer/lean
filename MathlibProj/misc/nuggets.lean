import Mathlib.Data.Nat.Init
import Mathlib.Order.Defs.Unbundled
import Mathlib.Data.Set.Operations

def order : ℕ × ℕ × ℕ → ℕ := fun (a, b, c) ↦ 6*a + 9*b + 20*c

theorem nuggets : Maximal (fun n ↦ n ∉ Set.range order) 43 := by
  constructor
  · simp only [Set.mem_range, Prod.exists, not_exists]; intro a b c
    rcases c with _ | _ | _ | c
    · unfold order; simp only; lia
    · unfold order; simp only [Nat.zero_add, Nat.mul_one, Nat.reduceEqDiff]; lia
    · unfold order; simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff]; lia
    · suffices order (a, b, c+3) ≥ 60 by lia
      unfold order; simp only [ge_iff_le]; lia
  · suffices ∀ y, y > 43 → y ∈ Set.range order by
      intro y hy _; by_contra c
      exact hy (this y (Nat.not_le.mp c))
    suffices ∀ y, y > 1 → ∃ a b, order (a, b, 0) = 3*y by
      intro y hy
      rcases (show 3 ∣ y ∨ 3 ∣ y+2 ∨ 3 ∣ y+1 by lia) with ht | ht | ht
      <;> obtain ⟨k, hk⟩ := ht
      · obtain ⟨a, b, hab⟩ := this k (by lia)
        exists (a, b, 0); rw[hab, hk]
      · obtain ⟨a, b, hab⟩ := this (k-14) (by lia)
        exists (a, b, 2); unfold order; unfold order at hab; lia
      · obtain ⟨a, b, hab⟩ := this (k-7) (by lia)
        exists (a, b, 1); unfold order; unfold order at hab; lia
    intro y hy
    rcases (show 3 ∣ y ∨ 3 ∣ y+2 ∨ 3 ∣ y+1 by lia) with ht | ht | ht
    <;> obtain ⟨k, hk⟩ := ht
    · exists 0, k; unfold order; lia
    · exists 2, k-2; unfold order; lia
    · exists 1, k-1; unfold order; lia
