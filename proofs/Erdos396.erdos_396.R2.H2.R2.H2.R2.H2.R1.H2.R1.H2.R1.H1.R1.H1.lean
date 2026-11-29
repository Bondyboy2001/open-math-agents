import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @Bondyboy2001
-- H1 := ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n p i hip hin hdiv
  have hm : i ≡ n [MOD p] := (Nat.modEq_iff_dvd' hin).2 hdiv
  rw [← hm]
  exact Nat.mod_eq_of_lt hip

