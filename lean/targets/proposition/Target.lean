import Mathlib

def wishpool_target_prop : Prop :=
  let cdso {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
    Finset.sum G.edgeFinset fun e =>
      Sym2.lift
        ⟨fun u v =>
            Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) /
              max (G.degree u : ℝ) (G.degree v : ℝ),
          fun u v => by
            dsimp
            rw [add_comm, max_comm]⟩ e
  let cyclomaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
    sInf {k : ℕ | ∃ s : Finset (Sym2 (Fin n)),
      s ⊆ G.edgeFinset ∧ s.card = k ∧ (G.deleteEdges s).IsAcyclic}
  ∀ (n ℓ : ℕ), 2 ≤ ℓ → 5 * (ℓ - 1) < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → cyclomaticNumber G = ℓ →
      (∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.Connected → cyclomaticNumber H = ℓ → cdso H ≤ cdso G) →
      ∃ lo hi : Fin n,
        ((G.degree lo = 2 ∨ G.degree lo = 3) ∧
          (∀ v : Fin n, G.degree lo ≤ G.degree v)) ∧
        ((G.degree hi = 2 ∨ G.degree hi = 3) ∧
          (∀ v : Fin n, G.degree v ≤ G.degree hi))
