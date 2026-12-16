import CoprimeSums

namespace CircularSums

-- Reserve six positions at the end of the zigzag to avoid the sum n + 1.
def zigzagTail (n i : ℕ) : ℕ :=
  if i = 0 then 0 else if 6 ≤ n - i then
    if i % 2 = n % 2 then n / 2 - i / 2 else n / 2 + i / 2
  else if n - i = 5 then 1
  else if n - i = 4 then n - 1
  else if n - i = 3 then n - 2
  else if n - i = 2 then 2
  else if n - i = 1 then n - 3
  else n

@[simp] theorem zigzagTail_zero (n : ℕ) : zigzagTail n 0 = 0 := by simp [zigzagTail]

@[simp] theorem zigzagTail_last {n : ℕ} (hn : 0 < n) : zigzagTail n n = n := by
  simp [zigzagTail, Nat.ne_of_gt hn]

theorem zigzagTail_le (n i : ℕ) : zigzagTail n i ≤ n := by
  unfold zigzagTail
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
theorem zigzagTail_inj {n i j : ℕ} (hn : 8 ≤ n) (hi : i ≤ n) (hj : j ≤ n)
    (h : zigzagTail n i = zigzagTail n j) : i = j := by
  unfold zigzagTail at h
  split_ifs at h <;> omega

set_option maxHeartbeats 1000000 in
private theorem zigzagTail_step {n i : ℕ} (hn : 8 ≤ n) (hi : i < n) :
    let s := zigzagTail n i + zigzagTail n (i + 1)
    s = n ∨ s = n - 1 ∨ s = 4 ∨ s + 3 = 2 * n ∨ 2 * s = n ∨ 2 * s + 1 = n := by
  dsimp only
  have hsucc : i + 1 ≠ 0 := by omega
  unfold zigzagTail
  simp only [hsucc, ite_false]
  split_ifs <;> omega

theorem zigzagTail_good {n i : ℕ} (hn : 8 ≤ n) (hi : i < n) (h3 : n % 3 = 2) :
    Good n (zigzagTail n i + zigzagTail n (i + 1)) := by
  rcases zigzagTail_step hn hi with h | h | h | h | h | h
  · rw [h]
    exact mid_good (by omega)
  · rw [h]
    exact prev_good (by omega) h3
  · rw [h]
    exact four_good (by omega)
  · exact end_good h
  · exact half_good (by omega) h
  · exact roundDown_good (by omega) h h3

end CircularSums
