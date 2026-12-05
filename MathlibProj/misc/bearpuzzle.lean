import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset in
theorem bear_puzzle (a b : Fin 100 → ℕ) : ∃ S : Finset (Fin 100), #S = 51 ∧
    (2 * ∑ n ∈ S, a n ≥ Finset.univ.sum a) ∧ (2 * ∑ n ∈ S, b n ≥ Finset.univ.sum b) := by
  by_cases h50 : ∃ S, (#S = 50 ∧ 2 * ∑ n ∈ S, a n ≥ univ.sum a ∧ 2 * ∑ n ∈ S, b n ≥ univ.sum b)
  · obtain ⟨S, hS⟩ := h50
    have hlt : #S < #(Finset.univ : Finset (Fin 100)) := by simp [hS.1]
    obtain ⟨n, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨insert n S, ?_, ?_, ?_⟩
    · simp only [card_insert_of_notMem hn.2, hS.1]
    · lia[sum_le_sum_of_subset (f := a) (subset_insert n S)]
    · lia[sum_le_sum_of_subset (f := b) (subset_insert n S)]
  obtain ⟨M, hM⟩ := by
    let L : Finset _ := {S | #S = 50 ∧ 2 * ∑ n ∈ S, a n < univ.sum a}
    apply exists_max_image L (fun S ↦ ∑ n ∈ S, a n)
    obtain ⟨W, hW⟩ := by
      apply Finset.exists_subset_card_eq (α := Fin 100) (s := Finset.univ) (n := 50)
      simp only [card_univ, Fintype.card_fin, Nat.reduceLeDiff]
    apply Set.nonempty_def.mpr; unfold L; by_contra c
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at c
    by_cases! hW2 : 2 * ∑ n ∈ W, b n ≥ univ.sum b
    · exact h50 ⟨W, ⟨hW.2, c W hW.2, hW2⟩⟩
    · have h1 : #Wᶜ = 50 := by lia[card_compl, Fintype.card_fin]
      have h2 : 2 * ∑ n ∈ Wᶜ, a n ≥ univ.sum a := c Wᶜ h1
      have h3 : 2 * ∑ n ∈ Wᶜ, b n ≥ univ.sum b := by lia[sum_add_sum_compl]
      exact h50 ⟨Wᶜ, ⟨h1, h2, h3⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hM
  obtain ⟨nmin, hnmin⟩ := by
    apply exists_min_image M a
    apply card_pos.mp
    simp[hM.1.1, Nat.zero_lt_succ]
  obtain ⟨nmax, hnmax⟩ := by
    apply exists_max_image Mᶜ a
    apply card_pos.mp
    rw[card_compl, hM.1.1]
    simp only [Fintype.card_fin, Nat.reduceSub, Nat.zero_lt_succ]
  have hpair : a nmin < a nmax := by
    by_contra! hcont
    have := calc ∑ n ∈ M, a n
      _ ≥ 50 * a nmin := by
        rw[←hM.1.1]
        exact Finset.card_nsmul_le_sum M a (a nmin) hnmin.2
      _ ≥ 50 * a nmax := Nat.mul_le_mul_left 50 hcont
      _ ≥ ∑ n ∈ Mᶜ, a n := by
        have : #Mᶜ = 50 := by simp only [card_compl, hM.1.1, Fintype.card_fin, Nat.reduceSub]
        rw[←this]
        exact Finset.sum_le_card_nsmul Mᶜ a (a nmax) hnmax.2
    exact (Nat.not_le_of_lt hM.1.2) (by lia[sum_add_sum_compl])
  refine ⟨insert nmax M, ?_, ?_, ?_⟩
  · simp only [card_insert_of_notMem (mem_compl.mp hnmax.1), hM.1.1]
  · suffices 2 * ∑ n ∈ (insert nmax M).erase nmin, a n ≥ univ.sum a by
      lia [sum_le_sum_of_subset (f := a) (erase_subset nmin (insert nmax M))]
    have hnminin := mem_insert_of_mem (b := nmax) hnmin.1
    have hnmaxnin := mem_compl.mp hnmax.1
    have hiec : #((insert nmax M).erase nmin) = 50 := by
      apply (Nat.add_left_inj (n := 1)).mp
      rw[card_erase_add_one hnminin]
      exact hM.1.1 ▸ card_insert_of_notMem hnmaxnin
    by_contra! c
    have := hM.2 ((insert nmax M).erase nmin) ⟨hiec, c⟩
    revert this; simp only [imp_false, not_le]
    have : ∑ x ∈ (insert nmax M).erase nmin, a x = ∑ x ∈ M, a x + (a nmax - a nmin) := by
      lia [add_sum_erase (insert nmax M) a hnminin, sum_insert (f := a) hnmaxnin]
    lia
  · exact calc 2 * ∑ n ∈ insert nmax M, b n
      _ ≥ 2 * ∑ n ∈ M, b n := by
        apply Nat.mul_le_mul_left
        exact sum_le_sum_of_subset (f := b) (subset_insert nmax M)
      _ ≥ univ.sum b := by
        by_contra! c
        exact h50 ⟨Mᶜ, by lia[card_compl, Fintype.card_fin, sum_add_sum_compl]⟩
