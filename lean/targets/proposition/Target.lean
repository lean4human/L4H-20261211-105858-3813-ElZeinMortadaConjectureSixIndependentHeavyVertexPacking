import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
    let heavy : V → Prop := fun v =>
      G.degree v = 3 ∧ ∀ u, G.Adj v u → G.degree u = 3
    (∀ v, G.degree v ≤ 3) →
    (∀ u v, heavy u → heavy v → ¬ G.Adj u v) →
    (∃ v, G.degree v = 3) →
    (∀ v, G.degree v = 3 → ∃ x y, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v) →
    ∃ c : V → Fin 3, ∀ u v, u ≠ v → c u = c v →
      if c u = 2 then (2 : ℕ∞) < G.edist u v else (1 : ℕ∞) < G.edist u v
