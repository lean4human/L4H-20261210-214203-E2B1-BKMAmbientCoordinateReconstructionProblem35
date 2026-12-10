import Mathlib

def wishpool_target_prop : Prop := (
∀ (N n : ℕ) (a x : Fin (N + 1) → ℝ) (q : Fin N → ℝ)
    (m c : Polynomial ℝ),
  0 < N → 0 < n → StrictMono a → StrictMono q →
  Finset.univ.sum (fun α : Fin (N + 1) => (x α) ^ 2) = 1 →
  m ≠ 0 → m.natDegree ≤ n → c.Monic → c.natDegree = 2 * N + n →
  let w : Polynomial ℝ :=
    Finset.univ.sum (fun α : Fin (N + 1) =>
      Polynomial.C ((x α) ^ 2) *
        (Finset.univ.erase α).prod (fun β => Polynomial.X - Polynomial.C (a β)))
  w = Finset.univ.prod (fun i : Fin N => Polynomial.X - Polynomial.C (q i)) →
  IsCoprime m w →
  let A : Matrix (Fin (n + 2 * N)) (Fin (n + 2 * N)) ℝ :=
    fun r j =>
      if j.val < n then
        ((Polynomial.X ^ (n - 1 - j.val)) * w ^ 2).coeff r.val
      else
        (-(m * Polynomial.X ^ (j.val - n))).coeff r.val
  let b : Fin (n + 2 * N) → ℝ :=
    fun r => (c - Polynomial.X ^ n * w ^ 2).coeff r.val
  let d : ℕ → ℝ := fun k =>
    Matrix.det (fun (r j : Fin (n + 2 * N)) => if j.val = k then b r else A r j) /
      Matrix.det A
  let u : Fin n → ℝ := fun j => -d j.val
  let quotient : Polynomial ℝ :=
    Finset.univ.sum (fun k : Fin (2 * N) =>
      Polynomial.C (d (n + k.val)) * Polynomial.X ^ k.val)
  Matrix.det A ≠ 0 ∧
    (Polynomial.X ^ n -
      Finset.univ.sum (fun j : Fin n =>
        Polynomial.C (u j) * Polynomial.X ^ (n - 1 - j.val))) * w ^ 2 -
      m * quotient = c
)
