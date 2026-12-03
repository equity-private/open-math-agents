import OMAReductions.R_wp_are_there_infinitely_many_prime_quadruplets_R1

-- Credit: @Oceanswave

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1.H1 := by
  intro h2
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k, hkN, hs⟩ := h2 N
  have key (m : ℕ) (hm : 11 ≤ m ∧ m ≤ 30 * k + 19 ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ ¬ 5 ∣ m)
      (h : ∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ 30 * k + 19 → ¬ q ∣ m) : m.Prime := by
    by_contra hnp
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    refine h _ hp ?_ ((Nat.minFac_sq_le_self (by omega) hnp).trans hm.2.1) (Nat.minFac_dvd m)
    have hd := Nat.minFac_dvd m
    have := hp.two_le
    set q := m.minFac
    by_contra! 
    interval_cases q <;> omega
  refine ⟨30 * k + 11, ⟨?_, ?_, ?_, ?_⟩, by omega⟩ <;> refine key _ (by omega) fun q a b c => ?_ <;>
    have := hs q a b c <;> (try simp only [add_assoc, Nat.reduceAdd]) <;> tauto
