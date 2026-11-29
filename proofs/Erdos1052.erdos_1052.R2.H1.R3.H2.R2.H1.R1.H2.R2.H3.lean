import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R2
-- Credit: @Bondyboy2001
-- H3 := ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R2.H3 := by
  intro a ha
  have ha0 : a ≠ 0 := by omega
  have h_even : Even (2 ^ a) := (even_two : Even (2 : ℕ)).pow_of_ne_zero ha0
  have h_odd : Odd (2 ^ a + 1) := h_even.add_one
  have h_not_dvd : ¬ 2 ∣ 1 + 2 ^ a := by
    rw [Nat.add_comm]
    exact h_odd.not_two_dvd_nat
  exact ⟨Nat.factorization_eq_zero_of_not_dvd h_not_dvd, h_odd⟩

