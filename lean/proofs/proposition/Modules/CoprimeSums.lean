import Mathlib

namespace CircularSums

private theorem gcd_dvd_residue (a b u v r : ℕ)
    (h : u * a = v * b + r ∨ v * b = u * a + r) : a.gcd b ∣ r := by
  have ha := (Nat.gcd_dvd_left a b).trans (Nat.dvd_mul_left a u)
  have hb := (Nat.gcd_dvd_right a b).trans (Nat.dvd_mul_left b v)
  rcases h with h | h
  · have hsub := Nat.dvd_sub ha hb
    rwa [show u * a - v * b = r by omega] at hsub
  · have hsub := Nat.dvd_sub hb ha
    rwa [show v * b - u * a = r by omega] at hsub

private theorem gcd_from_residue (a b u v r : ℕ)
    (h : u * a = v * b + r ∨ v * b = u * a + r)
    (hr : r.gcd b = 1) : a.gcd b = 1 := by
  have hd : a.gcd b ∣ r.gcd b :=
    Nat.dvd_gcd (gcd_dvd_residue a b u v r h) (Nat.gcd_dvd_right a b)
  exact Nat.dvd_one.mp (hr ▸ hd)

private theorem gcd_one_of_difference (a b u v : ℕ)
    (h : u * a = v * b + 1 ∨ v * b = u * a + 1) : a.gcd b = 1 :=
  gcd_from_residue a b u v 1 h (Nat.gcd_one_left b)

private theorem two_coprime_of_odd (m : ℕ) (hm : m % 2 = 1) : Nat.gcd 2 m = 1 := by
  rw [Nat.gcd_rec, hm]
  decide

private theorem three_coprime_of_not_multiple (m : ℕ) (hm : m % 3 ≠ 0) :
    Nat.gcd 3 m = 1 := by
  rw [Nat.gcd_rec]
  have hrem : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hrem with h | h <;> rw [h] <;> decide

private theorem four_coprime_of_odd (m : ℕ) (hm : m % 2 = 1) :
    Nat.gcd 4 m = 1 := by
  rw [Nat.gcd_rec]
  have hrem : m % 4 = 1 ∨ m % 4 = 3 := by omega
  rcases hrem with h | h <;> rw [h] <;> decide

def Good (n s : ℕ) : Prop :=
  s.gcd (2 * n - 1) = 1 ∧ s.gcd (2 * n + 1) = 1

theorem mid_good {n : ℕ} (hn : 0 < n) : Good n n :=
  ⟨gcd_one_of_difference _ _ 2 1 (by omega),
   gcd_one_of_difference _ _ 2 1 (by omega)⟩

theorem half_good {n s : ℕ} (hn : 0 < n) (hs : 2 * s = n) : Good n s :=
  ⟨gcd_one_of_difference _ _ 4 1 (by omega),
   gcd_one_of_difference _ _ 4 1 (by omega)⟩

theorem next_good {n : ℕ} (hn : 0 < n) (hn3 : n % 3 ≠ 2) : Good n (n + 1) :=
  ⟨gcd_from_residue _ _ 2 1 3 (by omega) (three_coprime_of_not_multiple _ (by omega)),
   gcd_one_of_difference _ _ 2 1 (by omega)⟩

theorem roundUp_good {n s : ℕ} (hn : 0 < n) (hs : 2 * s = n + 1)
    (hn3 : n % 3 ≠ 2) : Good n s := by
  have h := next_good hn hn3
  exact ⟨gcd_from_residue _ _ 2 0 (n + 1) (Or.inl (by omega)) h.1,
    gcd_from_residue _ _ 2 0 (n + 1) (Or.inl (by omega)) h.2⟩

theorem prev_good {n : ℕ} (hn : 0 < n) (hn3 : n % 3 = 2) : Good n (n - 1) :=
  ⟨gcd_one_of_difference _ _ 2 1 (by omega),
   gcd_from_residue _ _ 2 1 3 (by omega) (three_coprime_of_not_multiple _ (by omega))⟩

theorem roundDown_good {n s : ℕ} (hn : 0 < n) (hs : 2 * s + 1 = n)
    (hn3 : n % 3 = 2) : Good n s := by
  have h := prev_good hn hn3
  exact ⟨gcd_from_residue _ _ 2 0 (n - 1) (Or.inl (by omega)) h.1,
    gcd_from_residue _ _ 2 0 (n - 1) (Or.inl (by omega)) h.2⟩

theorem four_good {n : ℕ} (hn : 0 < n) : Good n 4 :=
  ⟨four_coprime_of_odd _ (by omega), four_coprime_of_odd _ (by omega)⟩

theorem end_good {n s : ℕ} (hs : s + 3 = 2 * n) : Good n s :=
  ⟨gcd_from_residue _ _ 1 1 2 (by omega) (two_coprime_of_odd _ (by omega)),
   gcd_from_residue _ _ 1 1 4 (by omega) (four_coprime_of_odd _ (by omega))⟩

end CircularSums
