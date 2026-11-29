import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R1_H1_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R3.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R3.H3.R1.H1.R1
-- Credit: @Bondyboy2001
-- H1 := ∀ q : ℕ, (∀ p : ℕ, p.Prime → ¬ p * p ∣ q) → Squarefree q

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R1_H1_R1.H1 := by
  intro q h
  exact Nat.squarefree_iff_prime_squarefree.2 h

