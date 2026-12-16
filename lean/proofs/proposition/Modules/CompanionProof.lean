import Zigzag
import ZigzagTail

namespace CircularSums

theorem fromList {n : ℕ} (hn : 0 < n) (p : ℕ → ℕ)
    (hzero : p 0 = 0) (hlast : p n = n) (hbound : ∀ i ≤ n, p i ≤ n)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, p i = p j → i = j)
    (hstep : ∀ i < n, Good n (p i + p (i + 1))) :
    ∃ e : Fin (n + 1) ≃ Fin (n + 1), e 0 = 0 ∧ e (Fin.last n) = Fin.last n ∧
      ∀ i : Fin (n + 1), Good n ((e i : ℕ) + (e (finRotate (n + 1) i) : ℕ)) := by
  let f (i : Fin (n + 1)) : Fin (n + 1) :=
    ⟨p i.val, Nat.lt_succ_of_le (hbound _ (Nat.le_of_lt_succ i.isLt))⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact hinj _ (Nat.le_of_lt_succ i.isLt) _ (Nat.le_of_lt_succ j.isLt)
      (congrArg Fin.val hij)
  refine ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩, ?_, ?_, ?_⟩
  · exact Fin.ext hzero
  · exact Fin.ext hlast
  intro i
  change Good n (p i.val + p (finRotate (n + 1) i).val)
  by_cases hi : i = Fin.last n
  · subst i
    rw [finRotate_last]
    change Good n (p n + p 0)
    simpa only [hlast, hzero, Nat.add_zero] using mid_good hn
  · rw [coe_finRotate_of_ne_last hi]
    apply hstep
    have hv := i.isLt
    have hne : i.val ≠ n := fun he => hi (Fin.ext he)
    omega

private theorem five_case :
    ∃ e : Fin (5 + 1) ≃ Fin (5 + 1), e 0 = 0 ∧ e (Fin.last 5) = Fin.last 5 ∧
      ∀ i : Fin (5 + 1), Good 5 ((e i : ℕ) + (e (finRotate (5 + 1) i) : ℕ)) := by
  refine ⟨Equiv.swap 2 4, ?_⟩
  unfold Good
  decide

theorem circularCompanion (n : ℕ) (hn : 0 < n) (htwo : n ≠ 2) :
    ∃ e : Fin (n + 1) ≃ Fin (n + 1), e 0 = 0 ∧ e (Fin.last n) = Fin.last n ∧
      ∀ i : Fin (n + 1), Good n ((e i : ℕ) + (e (finRotate (n + 1) i) : ℕ)) := by
  by_cases h3 : n % 3 = 2
  · by_cases h5 : n = 5
    · subst n
      exact five_case
    · have h8 : 8 ≤ n := by omega
      exact fromList hn (zigzagTail n) (zigzagTail_zero n) (zigzagTail_last hn)
        (fun i _ => zigzagTail_le n i) (fun _ hi _ hj => zigzagTail_inj h8 hi hj)
        (fun _ hi => zigzagTail_good h8 hi h3)
  · exact fromList hn (zigzag n) (zigzag_zero n) (zigzag_last hn)
      (fun i _ => zigzag_le n i) (fun _ hi _ hj => zigzag_inj hi hj)
      (fun _ hi => zigzag_good hi h3)

end CircularSums
