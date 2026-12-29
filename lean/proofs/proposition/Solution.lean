import Target
import Mathlib.Tactic

private lemma binaryTower_eq_nat (n : ℕ) (a : ℤ) (ha : 0 ≤ a) :
    ∃ k : ℕ, binaryTower140261 n a = (k : ℝ) := by
  induction n with
  | zero =>
    refine ⟨a.toNat, ?_⟩
    unfold binaryTower140261
    simp only [Function.iterate_zero, id_eq]
    have h : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
    exact_mod_cast h.symm
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨2 ^ k, ?_⟩
    unfold binaryTower140261 at hk ⊢
    rw [Function.iterate_succ_apply', hk]
    rw [Real.rpow_natCast]
    norm_cast

theorem wishpool_solution : wishpool_target_prop := by
  intro n a _ ha
  obtain ⟨k, hk⟩ := binaryTower_eq_nat n a ha
  exact ⟨(k : ℤ), by simpa using hk⟩
