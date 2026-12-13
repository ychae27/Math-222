import Mathlib
import Project.Monotone

theorem BolzanoWeierstrass (a : ℕ → ℝ) (hB : Bounded a) :
∃ m : ℕ → ℕ, StrictlyIncreasing m ∧ ∃ L, Converges (fun n => a (m n)) L := by
  obtain ⟨m, hm, hMono⟩ := EverySequenceHasMonotoneSubsequence a

  have hSubBounded : Bounded (fun n => a (m n)) := by
    exact SubsequenceBounded a m hB

  rcases hMono with hIncreasing | hDecreasing
  · obtain ⟨L, hL⟩ := MonotoneIncreasingConverges (fun n => a (m n)) hIncreasing hSubBounded
    use m
    constructor
    · exact hm
    · use L

  · obtain ⟨L, hL⟩ := MonotoneDecreasingConverges (fun n => a (m n)) hDecreasing hSubBounded
    use m
    constructor
    · exact hm
    · use L
