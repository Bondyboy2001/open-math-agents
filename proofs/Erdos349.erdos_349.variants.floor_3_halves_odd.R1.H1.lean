import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1
import Mathlib

/-! ⌊(3/2)^n⌋ = 3^n / 2^n, and its parity is bit n of 3^n, read off from 3^n % 2^(n+1). -/

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1.H1 := by
  intro h
  have hfloor : ∀ n : ℕ, ⌊(3 / 2 : ℝ) ^ n⌋ = ((3 ^ n / 2 ^ n : ℕ) : ℤ) := by
    intro n
    have e : (3 / 2 : ℝ) ^ n = ((3 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℕ) := by
      push_cast
      rw [div_pow]
    rw [e, Int.floor_div_natCast, Int.floor_natCast]
    norm_cast
  have hpar : ∀ n : ℕ, 2 ^ n ≤ 3 ^ n % 2 ^ (n + 1) → Odd ⌊(3 / 2 : ℝ) ^ n⌋ := by
    intro n hn
    rw [hfloor]
    rw [pow_succ, Nat.mod_mul] at hn
    have hlt : 3 ^ n % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
    rcases Nat.mod_two_eq_zero_or_one (3 ^ n / 2 ^ n) with h0 | h1
    · rw [h0] at hn
      first
        | exact (Int.even_coe_nat _).mpr (Nat.even_iff.mpr h0)
        | (exfalso; simp only [mul_one, mul_zero, add_zero] at hn; linarith)
    · rw [h1] at hn
      first
        | exact (Int.odd_coe_nat _).mpr (Nat.odd_iff.mpr h1)
        | (exfalso; simp only [mul_one, mul_zero, add_zero] at hn; linarith)
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  obtain ⟨n, hn, hc⟩ := h (B + 1)
  have := hB (hpar n hc)
  omega
