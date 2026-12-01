import Mathlib.Data.Nat.Basic
import Mathlib.Basic.Real.Basic

def bounded (a : ℕ → ℝ) := ∃ M : ℝ, ∀ n, |a n| ≤ M

def approaches (a : ℕ → ℝ) (L : ℝ) := ∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n ≥ N, |a n - L| ≤ ε

example (a b : ℕ → ℝ) (ha : approaches a 0) (hb : bounded b) :
    approaches (fun n ↦ a n * b n) 0 := by
  intro ε hε; simp only [sub_zero, abs_mul]
  obtain ⟨M, hM⟩ := hb
  have hMogz : M+1 > 0 := calc
      0 ≤ |b 0| := abs_nonneg (b 0)
      _ ≤ M := hM 0
      _ < M + 1 := lt_add_one M
  obtain ⟨N, hN⟩ := ha (ε / (M+1)) (div_pos hε hMogz)
  simp only [sub_zero] at hN
  exists N; intro n hn
  exact calc |a n| * |b n|
    _ ≤ (ε / (M+1)) * (M+1) := by
      apply mul_le_mul_of_nonneg (hN n hn) ?_ (abs_nonneg (a n)) (Std.le_of_lt hMogz)
      exact le_trans (hM n) (by simp only [le_add_iff_nonneg_right, zero_le_one])
    _ = ε := div_mul_cancel₀ _ (Ne.symm (Std.ne_of_lt hMogz))
