import CoprimeSums

namespace CircularSums

-- The middle of the list alternates across its midpoint. Keep the endpoints fixed.
def zigzag (n i : ℕ) : ℕ :=
  if i = 0 then 0 else if n ≤ i then n
  else if n % 2 = 0 then
    if i % 2 = 0 then n / 2 + i / 2 else n / 2 - i / 2
  else
    if i % 2 = 0 then n / 2 + 1 - i / 2 else n / 2 + 1 + i / 2

@[simp] theorem zigzag_zero (n : ℕ) : zigzag n 0 = 0 := by simp [zigzag]

@[simp] theorem zigzag_last {n : ℕ} (hn : 0 < n) : zigzag n n = n := by
  simp [zigzag, Nat.ne_of_gt hn]

theorem zigzag_le (n i : ℕ) : zigzag n i ≤ n := by
  unfold zigzag
  split_ifs <;> omega

theorem zigzag_inj {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : zigzag n i = zigzag n j) : i = j := by
  unfold zigzag at h
  split_ifs at h <;> omega

private theorem zigzag_step {n i : ℕ} (hi : i < n) :
    let s := zigzag n i + zigzag n (i + 1)
    s = n ∨ s = n + 1 ∨ 2 * s = n ∨ 2 * s = n + 1 := by
  dsimp only
  have hsucc : i + 1 ≠ 0 := by omega
  unfold zigzag
  simp only [hsucc, ite_false]
  split_ifs <;> omega

theorem zigzag_good {n i : ℕ} (hi : i < n) (h3 : n % 3 ≠ 2) :
    Good n (zigzag n i + zigzag n (i + 1)) := by
  rcases zigzag_step hi with h | h | h | h
  · rw [h]
    exact mid_good (by omega)
  · rw [h]
    exact next_good (by omega) h3
  · exact half_good (by omega) h
  · exact roundUp_good (by omega) h h3

end CircularSums
