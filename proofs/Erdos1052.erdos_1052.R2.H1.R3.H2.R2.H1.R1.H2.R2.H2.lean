import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R2
-- Credit: @Bondyboy2001
-- H2 := ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R2.H2 := by
  intro p e hp hp2 hp4 hodd
  obtain ⟨k, hk⟩ := hodd
  subst e
  have hp3 : p ≡ 3 [MOD 4] := hp4
  have hpepow : p ^ (2 * k + 1) ≡ 3 ^ (2 * k + 1) [MOD 4] := hp3.pow _
  have hdecomp : (3 : ℕ) ^ (2 * k + 1) = (3 ^ 2) ^ k * 3 := by
    rw [pow_add, pow_mul]
    simp
  have hbase : (3 : ℕ) ^ 2 ≡ 1 [MOD 4] := rfl
  have h1pow : (3 ^ 2) ^ k ≡ 1 [MOD 4] := by
    simpa using hbase.pow k
  have h3pow : (3 ^ 2) ^ k * 3 ≡ 3 [MOD 4] := by
    simpa using h1pow.mul (Nat.ModEq.refl 3)
  have h3pow' : 3 ^ (2 * k + 1) ≡ 3 [MOD 4] := by
    rw [hdecomp]
    exact h3pow
  have hpe3 : p ^ (2 * k + 1) ≡ 3 [MOD 4] := hpepow.trans h3pow'
  have hsum : 1 + p ^ (2 * k + 1) ≡ 1 + 3 [MOD 4] := (Nat.ModEq.refl 1).add hpe3
  have hsum0 : 1 + p ^ (2 * k + 1) ≡ 0 [MOD 4] := hsum.trans rfl
  have hdvd4 : 4 ∣ 1 + p ^ (2 * k + 1) := Nat.modEq_zero_iff_dvd.mp hsum0
  have hn0 : 1 + p ^ (2 * k + 1) ≠ 0 := by positivity
  have hdvd22 : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1) := by simpa using hdvd4
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hdvd22

