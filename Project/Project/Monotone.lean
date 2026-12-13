import Mathlib

def Bounded (a : ℕ → ℝ) : Prop :=
  ∃ M, ∀ n, |a n| ≤ M

def Converges (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε

theorem MonotoneIncreasingConverges (a : ℕ → ℝ) (h : ∀ n, a n ≤ a (n + 1)) (hB : Bounded a) :
  ∃ L, Converges a L := by
  obtain ⟨M, hM⟩ := hB
  -- Since a is bounded, there exists M such that |a n| ≤ M for all n.

  let S : Set ℝ := Set.range a

  have hS : BddAbove S := by
    use M
    intro x hx
    obtain ⟨n, hn⟩ := hx
    rw [← hn]
    exact (abs_le.mp (hM n)).2
    -- Show that S is bounded above by M.
    -- Every x in S equals a n for some n, and |a n| ≤ M implies a n ≤ M.

  have hNonempty : S.Nonempty := by
    use a 0
    exact Set.mem_range_self 0
    -- Show that S is nonempty, since a 0 is an element of S.

  let u := sSup S
  use u
  intro ε hε

  have h1 : ∃ k, a k > u - ε := by

    have hless : u - ε < u := by linarith
    obtain ⟨x, hx, hbigger⟩ := by
      exact exists_lt_of_lt_csSup hNonempty hless
    obtain ⟨k, hk⟩ := hx

    use k
    rw [hk]
    exact hbigger

  obtain ⟨k, hk⟩ := h1
  use k
  intro n hn
  -- Choose this k as our cutoff index N.
  -- We must show that |a n - u| < ε for every n ≥ k.

  have hMono : Monotone a := by
    exact monotone_nat_of_le_succ h
    -- Since a is monotonically increasing, k ≤ n implies a k ≤ a n.

  have hLower : a k ≤ a n := by
    exact hMono hn

  have hUpper : a n ≤ u := by
    apply le_csSup hS
    exact Set.mem_range_self n
    -- Since u is the supremum of S, every term a n is at most u.

  rw [abs_lt]
  constructor
  · linarith
  · linarith

theorem MonotoneDecreasingConverges (a : ℕ → ℝ) (h : ∀ n, a (n + 1) ≤ a n) (hB : Bounded a) :
  ∃ L, Converges a L := by
  obtain ⟨M, hM⟩ := hB

  let S : Set ℝ := Set.range a

  -- Show that S is bounded below by -M.
  have hS : BddBelow S := by
    use -M
    intro x hx
    obtain ⟨n, hn⟩ := hx
    rw [← hn]
    exact (abs_le.mp (hM n)).1

  have hNonempty : S.Nonempty := by
    use a 0
    exact Set.mem_range_self 0

  -- Let u be the infimum of S.
  let u := sInf S
  use u
  intro ε hε

  -- Find a term a k smaller than u + ε.
  have h1 : ∃ k, a k < u + ε := by
    have hless : u < u + ε := by linarith

    obtain ⟨x, hx, hbigger⟩ := by
      exact exists_lt_of_csInf_lt hNonempty hless
    obtain ⟨k, hk⟩ := hx
    use k
    rw [hk]
    exact hbigger

  obtain ⟨k, hk⟩ := h1
  use k
  intro n hn

  have hMono : Antitone a := by
    exact antitone_nat_of_succ_le h

  have hUpper : a n ≤ a k := by
    exact hMono hn

  have hLower : u ≤ a n := by
    apply csInf_le hS
    exact Set.mem_range_self n

  rw [abs_lt]
  constructor
  · linarith
  · linarith

def StrictlyIncreasing (f : ℕ → ℕ) : Prop :=
  ∀ n, f n < f (n + 1)

def MonotoneIncreasing (a : ℕ → ℝ) : Prop :=
  ∀ n, a n ≤ a (n + 1)

def MonotoneDecreasing (a : ℕ → ℝ) : Prop :=
  ∀ n, a (n + 1) ≤ a n

theorem EverySequenceHasMonotoneSubsequence (a : ℕ → ℝ) :
  ∃ m : ℕ → ℕ, StrictlyIncreasing m ∧ (MonotoneIncreasing (fun n => a (m n)) ∨
  MonotoneDecreasing (fun n => a (m n))) := by
  let S : Set ℕ := {m | ∀ n, n > m → a n ≤ a m}

  by_cases hS : S.Infinite
  · let m : ℕ → ℕ := Nat.nth (fun n => n ∈ S)

    have hIncreasing : ∀ k, m k < m (k + 1) := by
      intro k
      exact Nat.nth_strictMono hS (Nat.lt_succ_self k)

    have hDecreasing : ∀ k, a (m (k + 1)) ≤ a (m k) := by
      intro k
      have hk : m k ∈ S := Nat.nth_mem_of_infinite hS k
      exact hk (m (k + 1)) (hIncreasing k)

    use m
    constructor
    · exact hIncreasing
    · right
      exact hDecreasing

  · have hFinite : S.Finite := Set.not_infinite.mp hS
    have hBounded : BddAbove S := hFinite.bddAbove
    obtain ⟨u, hu⟩ := hBounded

    have hOutside : ∀ m > u, m ∉ S := by
      intro m hm hPeak
      have hle : m ≤ u := hu hPeak
      omega

    have hNext : ∀ m > u, ∃ n > m, a m < a n := by
      intro m hm
      have hFailure : ¬ ∀ n, n > m → a n ≤ a m :=
        hOutside m hm
      push Not at hFailure
      exact hFailure

    let next : ℕ → ℕ := fun m =>
      if hm : u < m then
        Classical.choose (hNext m hm)
      else
        m + 1

    have hStep : ∀ m > u, m < next m ∧ a m < a (next m) := by
      intro m hm
      simp only [next, dite_eq_left hm]
      exact Classical.choose_spec (hNext m hm)

    let m : ℕ → ℕ := fun k =>
      Nat.rec (u + 1) (fun _ previous => next previous) k

    have hmAbove : ∀ k, u < m k := by
      intro k
      induction k with
      | zero =>
          change u < u + 1
          exact Nat.lt_succ_self u
      | succ k ih =>
          change u < next (m k)
          have hLater : m k < next (m k) := (hStep (m k) ih).1
          exact lt_trans ih hLater

    use m
    constructor
    · intro k
      change m k < next (m k)
      exact (hStep (m k) (hmAbove k)).1
    · left
      intro k
      change a (m k) ≤ a (next (m k))
      exact le_of_lt (hStep (m k) (hmAbove k)).2

theorem SubsequenceBounded (a : ℕ → ℝ) (m : ℕ → ℕ)
    (hB : Bounded a) :
    Bounded (fun n => a (m n)) := by
  obtain ⟨M, hM⟩ := hB
  use M
  intro n
  exact hM (m n)
