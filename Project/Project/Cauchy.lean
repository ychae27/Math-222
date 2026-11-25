import Mathlib

def Converges (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε

def IsCauchy (a : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |a m - a n| < ε

def Bounded (a : ℕ → ℝ) : Prop :=
  ∃ M, ∀ n, |a n| ≤ M

lemma TriangularIneq (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  exact abs_add_le x y

theorem IsCauchyImpliesBounded (a : ℕ → ℝ) (h : IsCauchy a) : Bounded a := by
  obtain ⟨N, hN⟩ := h 1 (by linarith)
  have h1 : ∀ n ≥ N, |a n - a N| < 1 := by
    intro n hn
    exact hN n hn N (by linarith)
  have h2 : ∀ n ≥ N, |a n| < |a N| + 1 := by
    intro n hn
    calc
      |a n| = |(a n - a N) + a N| := by rw [sub_add_cancel]
      _ ≤ |a n - a N| + |a N| := by exact TriangularIneq (a n - a N) (a N)
      _ < 1 + |a N| := by rel [h1 n hn]
      _ = |a N| + 1 := by ring

  let L : List ℕ := (List.range (N + 1))
  let L' : List ℝ := List.map (fun k => |a k|) L
  let M := max (|a N| + 1) (L'.max (by simp [L, L']))

  use M
  intro n
  by_cases hn : n ≥ N
  · calc
      |a n| ≤ |a N| + 1 := by exact le_of_lt (h2 n hn)
      _ ≤ M := by exact le_max_left _ _
  · have h3 : n ∈ L := by
      apply List.mem_range.mpr
      omega
    have h4 : |a n| ≤ L'.max (by simp [L, L']) := by
      apply List.le_max_of_mem
      sorry
    calc
      |a n| ≤ L'.max (by simp [L, L']) := by exact h4
      _ ≤ M := by exact le_max_right _ _

theorem ConvergesImpliesCauchy (a : ℕ → ℝ) (L : ℝ) (h : Converges a L) : IsCauchy a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
  use N
  intro m hm n hn
  calc
    |a m - a n| = |(a m - L) + (L - a n)| := by ring_nf
    _ ≤ |a m - L| + |L - a n| := by
      exact TriangularIneq (a m - L) (L - a n)
    _ < ε / 2 + ε / 2 := by
      rw [abs_sub_comm L (a n)]
      rel [hN m hm, hN n hn]
    _ = ε := by linarith
