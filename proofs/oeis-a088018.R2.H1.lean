import OMAReductions.R_oeis_a088018_R2

-- Step oeis-a088018.R2.H1: hypothesis H1 of reduction oeis-a088018.R2
-- Credit: @Bondyboy2001
-- Finite twin-prime cover of 6 < n ≤ 2000.

theorem OMA.solution : OMA.R_oeis_a088018_R2.H1 := by
  intro n hn6 hn2000
  by_cases h11 : n ≤ 11
  · exact ⟨11, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h17 : n ≤ 17
  · exact ⟨17, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h29 : n ≤ 29
  · exact ⟨29, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h41 : n ≤ 41
  · exact ⟨41, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h71 : n ≤ 71
  · exact ⟨71, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h137 : n ≤ 137
  · exact ⟨137, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h269 : n ≤ 269
  · exact ⟨269, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h521 : n ≤ 521
  · exact ⟨521, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h1031 : n ≤ 1031
  · exact ⟨1031, by omega, by omega, by norm_num, by norm_num⟩
  · exact ⟨2027, by omega, by omega, by norm_num, by norm_num⟩
