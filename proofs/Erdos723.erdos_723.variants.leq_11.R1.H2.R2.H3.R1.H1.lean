import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1

/-! Direct counting proof of the weight-sixteen profile. -/
-- Credit: @Bondyboy2001; counting lemmas adapted from the original proof by @avivorly.
open Finset

namespace OrderTen
def pointsOnLine (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) (l : Fin 111) :
    Finset (Fin 111) :=
  S.filter fun p => incidence l p = true

lemma sum_pointsOnLine (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (S : Finset (Fin 111)) :
    (∑ l, (pointsOnLine incidence S l).card) = S.card * 11 := by
  calc
    _ = ∑ l : Fin 111, ∑ p ∈ S, if incidence l p = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_filter]
      simp [pointsOnLine]
    _ = ∑ p ∈ S, (Finset.univ.filter fun l => incidence l p = true).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp
    _ = _ := by simp [columnSize]

end OrderTen

namespace OrderTenCaseShapes
lemma sum_ordered_pairs (incidence : Fin 111 → Fin 111 → Bool)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) :
    (∑ l, (OrderTen.pointsOnLine incidence S l).offDiag.card) = S.offDiag.card := by
  classical
  have on_line (l : Fin 111) : (OrderTen.pointsOnLine incidence S l).offDiag =
      S.offDiag.filter (fun pq => incidence l pq.1 = true ∧ incidence l pq.2 = true) := by
    ext pq
    simp only [Finset.mem_offDiag, OrderTen.pointsOnLine, Finset.mem_filter]
    tauto
  calc
    _ = ∑ l : Fin 111, ∑ pq ∈ S.offDiag,
        if incidence l pq.1 = true ∧ incidence l pq.2 = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [on_line, ← Finset.sum_filter]
      simp
    _ = ∑ pq ∈ S.offDiag, (1 : ℕ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro pq member
      obtain ⟨l, on_both, unique⟩ := columnPairs pq.1 pq.2 (Finset.mem_offDiag.mp member).2.2
      have lines : (Finset.univ.filter (fun k => incidence k pq.1 = true ∧ incidence k pq.2 = true)) =
          {l} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨unique k, fun eq => eq.symm ▸ on_both⟩
      rw [← Finset.sum_filter, lines]
      simp
    _ = _ := by simp

def linesWithIntersection (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) (k : ℕ) :
    Finset (Fin 111) := Finset.univ.filter fun l => (OrderTen.pointsOnLine incidence S l).card = k

def atPoint (incidence : Fin 111 → Fin 111 → Bool) (p : Fin 111) : Finset (Fin 111) :=
  Finset.univ.filter fun l => incidence l p = true

lemma sum_pencil_avoiding_center (incidence : Fin 111 → Fin 111 → Bool)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) (p : Fin 111) (not_center : p ∉ S) :
    (∑ l ∈ atPoint incidence p, (OrderTen.pointsOnLine incidence S l).card) = S.card := by
  classical
  calc
    _ = ∑ l ∈ atPoint incidence p, ∑ q ∈ S, if incidence l q = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_filter]
      simp [OrderTen.pointsOnLine]
    _ = ∑ q ∈ S, (1 : ℕ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q hq
      have distinct : p ≠ q := fun equal => not_center (equal.symm ▸ hq)
      obtain ⟨l, on_both, unique⟩ := columnPairs p q distinct
      have one_line : (atPoint incidence p).filter (fun k => incidence k q = true) = {l} := by
        ext k
        simp only [atPoint, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨unique k, fun eq => eq.symm ▸ on_both⟩
      rw [← Finset.sum_filter, one_line]
      simp
    _ = _ := by simp

lemma even_set_line_bound (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (atPoint incidence p).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111))
    (even_lines : ∀ l, 2 ∣ (OrderTen.pointsOnLine incidence S l).card) (l : Fin 111) :
    (OrderTen.pointsOnLine incidence S l).card ≤ S.card - 10 := by
  classical
  by_cases empty : (OrderTen.pointsOnLine incidence S l).card = 0
  · simp [empty]
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
  obtain ⟨in_S, on_l⟩ := Finset.mem_filter.mp hp
  let L := atPoint incidence p
  have l_mem : l ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, on_l⟩
  have L_size : L.card = 11 := columnSize p
  let k := fun m => (OrderTen.pointsOnLine incidence (S.erase p) m).card
  have total : (∑ m ∈ L, k m) = S.card - 1 := by
    dsimp only [L, k]
    rw [sum_pencil_avoiding_center incidence columnPairs _ p (by simp),
      Finset.card_erase_of_mem in_S]
  have on_pencil (m : Fin 111) (hm : m ∈ L) :
      (OrderTen.pointsOnLine incidence S m).card = k m + 1 := by
    have p_mem : p ∈ OrderTen.pointsOnLine incidence S m :=
      Finset.mem_filter.mpr ⟨in_S, (Finset.mem_filter.mp hm).2⟩
    have erase_commutes : OrderTen.pointsOnLine incidence (S.erase p) m =
        (OrderTen.pointsOnLine incidence S m).erase p := by
      ext q
      simp [OrderTen.pointsOnLine, and_assoc]
    dsimp only [k]
    rw [erase_commutes, Finset.card_erase_of_mem p_mem]
    have := Finset.card_pos.mpr ⟨p, p_mem⟩
    omega
  have one_le (m : Fin 111) (hm : m ∈ L) : 1 ≤ k m := by
    have even := even_lines m
    rw [on_pencil m hm] at even
    omega
  have other_lines := Finset.sum_le_sum (s := L.erase l)
    (f := fun _ => (1 : ℕ)) (g := k) (fun m hm => one_le m (Finset.mem_of_mem_erase hm))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem l_mem,
    L_size] at other_lines
  have separated := Finset.sum_erase_add L k l_mem
  rw [total] at separated
  have lower := one_le l l_mem
  rw [on_pencil l l_mem]
  omega

def supportDegree (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (k : ℕ) (p : Fin 111) : Finset (Fin 111) :=
  OrderTen.pointsOnLine (Function.swap incidence) (linesWithIntersection incidence S k) p

lemma mem_supportDegree {incidence : Fin 111 → Fin 111 → Bool} {S : Finset (Fin 111)}
    {k : ℕ} {p l : Fin 111} :
    l ∈ supportDegree incidence S k p ↔
      (OrderTen.pointsOnLine incidence S l).card = k ∧ incidence l p = true := by
  unfold supportDegree
  rw [OrderTen.pointsOnLine, Finset.mem_filter]
  unfold linesWithIntersection
  rw [Finset.mem_filter]
  simp

lemma sum_pencil_containing_center (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (atPoint incidence p).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) (p : Fin 111) (inside : p ∈ S) :
    (∑ l ∈ atPoint incidence p, (OrderTen.pointsOnLine incidence S l).card) = S.card + 10 := by
  have without := sum_pencil_avoiding_center incidence columnPairs (S.erase p) p (by simp)
  rw [Finset.card_erase_of_mem inside] at without
  have split (l : Fin 111) (hl : l ∈ atPoint incidence p) :
      (OrderTen.pointsOnLine incidence S l).card =
        (OrderTen.pointsOnLine incidence (S.erase p) l).card + 1 := by
    have member : p ∈ OrderTen.pointsOnLine incidence S l :=
      Finset.mem_filter.mpr ⟨inside, (Finset.mem_filter.mp hl).2⟩
    have same : OrderTen.pointsOnLine incidence (S.erase p) l =
        (OrderTen.pointsOnLine incidence S l).erase p := by
      ext q
      simp [OrderTen.pointsOnLine, and_assoc]
    rw [same, Finset.card_erase_of_mem member]
    have := Finset.card_pos.mpr ⟨p, member⟩
    omega
  calc
    _ = ∑ l ∈ atPoint incidence p, ((OrderTen.pointsOnLine incidence (S.erase p) l).card + 1) :=
      Finset.sum_congr rfl split
    _ = _ := by
      rw [Finset.sum_add_distrib, without]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, columnSize]
      have := Finset.card_pos.mpr ⟨p, inside⟩
      omega


lemma sixteen_even_line_counts (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (atPoint incidence p).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) (size : S.card = 16)
    (shape : ∀ l, let k := (OrderTen.pointsOnLine incidence S l).card
      2 ∣ k ∧ k ≤ 6) :
    let n (j : Nat) := (linesWithIntersection incidence S j).card
    n 4 + 3*n 6 = 8 ∧ n 2 = 72 + 3*n 6 ∧ n 0 + n 6 = 31 := by
  intro n
  let k := fun l => (OrderTen.pointsOnLine incidence S l).card
  have lk (l : Fin 111) : k l = 0 ∨ k l = 2 ∨ k l = 4 ∨ k l = 6 := by
    have bounds : 2 ∣ k l ∧ k l ≤ 6 := shape l
    omega
  have points : (∑ l, k l) = 176 := by
    change (∑ l, (OrderTen.pointsOnLine incidence S l).card) = _
    rw [OrderTen.sum_pointsOnLine incidence columnSize, size]
  have pairs : (∑ l, (k l*k l - k l)) = 240 := by
    calc
      _ = ∑ l, (OrderTen.pointsOnLine incidence S l).offDiag.card := by simp only [k, Finset.offDiag_card]
      _ = S.offDiag.card := sum_ordered_pairs incidence columnPairs S
      _ = _ := by rw [Finset.offDiag_card, size]
  have count (j : ℕ) : (∑ l : Fin 111, if k l = j then (1 : ℕ) else 0) = n j := by
    rw [← Finset.sum_filter]
    simp [n, linesWithIntersection, k]
  have high (l : Fin 111) :
      (k l*k l - k l) = k l + 8*(if k l = 4 then 1 else 0) + 24*(if k l = 6 then 1 else 0) := by
    rcases lk l with h | h | h | h <;> simp [h]
  have n4 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => high l)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, count, points, pairs] at n4
  have all (l : Fin 111) :
      k l = 2*(if k l = 2 then 1 else 0) + 4*(if k l = 4 then 1 else 0) + 6*(if k l = 6 then 1 else 0) := by
    rcases lk l with h | h | h | h <;> simp [h]
  have n2 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => all l)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, count, points] at n2
  have total (l : Fin 111) : (1 : ℕ) =
      (if k l = 0 then 1 else 0) + (if k l = 2 then 1 else 0) +
        (if k l = 4 then 1 else 0) + (if k l = 6 then 1 else 0) := by
    rcases lk l with h | h | h | h <;> simp [h]
  have n0 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => total l)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Fintype.card_fin, Finset.card_univ,
    nsmul_eq_mul, mul_one, count] at n0
  omega

lemma sixteen_even_point_degrees (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (atPoint incidence p).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) (size : S.card = 16)
    (shape : ∀ l, let k := (OrderTen.pointsOnLine incidence S l).card
      2 ∣ k ∧ k ≤ 6) (p : Fin 111) (hp : p ∈ S) :
    (supportDegree incidence S 4 p).card + 2 * (supportDegree incidence S 6 p).card = 2 := by
  let k := fun l => (OrderTen.pointsOnLine incidence S l).card
  let L := atPoint incidence p
  have total : (∑ l ∈ L, k l) = 26 := by
    change (∑ l ∈ atPoint incidence p, (OrderTen.pointsOnLine incidence S l).card) = _
    rw [sum_pencil_containing_center incidence columnSize columnPairs S p hp, size]
  have count (j : Nat) : (∑ l ∈ L, if k l = j then (1 : ℕ) else 0) = (supportDegree incidence S j p).card := by
    have split : (L.filter fun l => k l = j) = supportDegree incidence S j p := by
      ext l
      simp only [Finset.mem_filter, L, atPoint, Finset.mem_univ, true_and, mem_supportDegree, k, and_comm]
    rw [← Finset.sum_filter, split]
    simp
  have add (l : Fin 111) (hl : l ∈ L) :
      k l = 2 + 2 * (if k l = 4 then 1 else 0) + 4 * (if k l = 6 then 1 else 0) := by
    have hit : p ∈ OrderTen.pointsOnLine incidence S l :=
      Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp hl).2⟩
    have positive : 0 < k l := Finset.card_pos.mpr ⟨p, hit⟩
    have bounds : 2 ∣ k l ∧ k l ≤ 6 := shape l
    have cases : k l = 2 ∨ k l = 4 ∨ k l = 6 := by omega
    rcases cases with h | h | h <;> simp [h]
  have all := Finset.sum_congr (s₁ := L) rfl add
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, count, total] at all
  rw [show L.card = 11 from columnSize p] at all
  omega

theorem word_line_sum (inc : Fin 111 → Fin 111 → Bool)
    (row : ∀ l, (univ.filter fun p => inc l p = true).card = 11)
    (pairs : ∀ l m, l ≠ m → ∃! p, inc l p = true ∧ inc m p = true)
    (a : Fin 111 → ZMod 2) (l : Fin 111) :
    (∑ p ∈ univ.filter (fun p => inc l p = true),
      ∑ m, a m * (if inc m p = true then 1 else 0)) = ∑ m, a m := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have h : ((univ.filter fun p => inc l p = true).filter fun p => inc m p = true).card =
      if l = m then 11 else 1 := by
    by_cases eq : l = m
    · subst m
      rw [Finset.filter_filter]
      simpa using row l
    · obtain ⟨p, hp, hu⟩ := pairs l m eq
      rw [if_neg eq, Finset.card_eq_one]
      refine ⟨p, ?_⟩
      ext q
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨hu q, fun e => e.symm ▸ hp⟩
  rw [Finset.sum_const, nsmul_eq_mul, h]
  split <;> simp [show (11 : ZMod 2) = 1 by decide]

/-- A word of even weight has even intersection with every line. -/
lemma word_support_even (inc : Fin 111 → Fin 111 → Bool)
    (row : ∀ l, (univ.filter fun p => inc l p = true).card = 11)
    (rp : ∀ l m, l ≠ m → ∃! p, inc l p = true ∧ inc m p = true)
    (a : Fin 111 → ZMod 2) (S : Finset (Fin 111))
    (ha : ∀ p : Fin 111, (∑ l, a l * (if inc l p = true then 1 else 0)) = if p ∈ S then 1 else 0)
    (size : S.card = 16) (l : Fin 111) :
    2 ∣ (OrderTen.pointsOnLine inc S l).card := by
  have hs : (∑ p : Fin 111, ∑ m, a m * (if inc m p = true then 1 else 0)) = ∑ m, a m := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, row m]
    rw [show ((11 : ℕ) : ZMod 2) = 1 by decide, one_mul]
  simp_rw [ha] at hs
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, size] at hs
  have zero : ∑ m, a m = 0 := hs.symm.trans (by decide)
  have h := word_line_sum inc row rp a l
  simp_rw [ha] at h
  rw [← Finset.sum_filter] at h
  have eq : ((univ.filter fun p => inc l p = true).filter fun p => p ∈ S) =
      OrderTen.pointsOnLine inc S l := by
    ext p
    simp [OrderTen.pointsOnLine, and_comm]
  rw [eq, Finset.sum_const, nsmul_eq_mul, mul_one, zero] at h
  apply Nat.dvd_of_mod_eq_zero
  exact (ZMod.val_natCast 2 _).symm.trans (congrArg ZMod.val h)

end OrderTenCaseShapes

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1.H1 := by
  intro incidence rowSize columnSize rowPairs columnPairs
  dsimp only
  intro a weight
  let w (p : Fin 111) : ZMod 2 := ∑ l, a l * (if incidence l p = true then 1 else 0)
  let S := univ.filter fun p => w p ≠ 0
  have size : S.card = 16 := weight
  have ha (p : Fin 111) : w p = if p ∈ S then 1 else 0 := by
    have bin : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases bin (w p) with h | h <;> simp [S,h]
  have even := OrderTenCaseShapes.word_support_even incidence rowSize rowPairs a S ha size
  have shape (l : Fin 111) : 2 ∣ (OrderTen.pointsOnLine incidence S l).card ∧
      (OrderTen.pointsOnLine incidence S l).card ≤ 6 := by
    have h := OrderTenCaseShapes.even_set_line_bound incidence columnSize columnPairs S even l
    rw [size] at h
    exact ⟨even l, h⟩
  have counts := OrderTenCaseShapes.sixteen_even_line_counts incidence columnSize columnPairs S size shape
  refine ⟨S, size, shape, counts, ?_⟩
  intro p hp
  have degree := OrderTenCaseShapes.sixteen_even_point_degrees incidence columnSize columnPairs S size shape p hp
  have countsAt (j : Nat) : OrderTenCaseShapes.supportDegree incidence S j p =
      Finset.univ.filter (fun l => (S.filter fun q => incidence l q = true).card = j ∧ incidence l p = true) := by
    ext l
    simp [OrderTenCaseShapes.mem_supportDegree, OrderTen.pointsOnLine]
  rw [countsAt, countsAt] at degree
  exact degree
