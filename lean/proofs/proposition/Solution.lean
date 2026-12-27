import Target
import Descent

/-!
El Zein and Mortada, arXiv:2603.25113v1, Conjecture 6.

Transversal uses Hall's theorem to hit every triangle with a 2-packing.
OddCore extracts an odd obstruction when the rest is not bipartite.
Exchange and Descent remove such an obstruction without creating a new one.
The construction also works when the graph has no vertices of degree three.
-/

/-- Convert the local packing and a two-colouring of its complement
to the three distance conditions, including disconnected pairs. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ G _ heavy sub sat _ tri
  obtain ⟨B, hp, f, proper⟩ := Packing.exists_packing (G := G) ⟨sub, sat, tri⟩
  let c : V → Fin 3 := fun x => if x ∈ B then 2 else if f x then 1 else 0
  have blue (x : V) : c x = 2 ↔ x ∈ B := by
    by_cases hx : x ∈ B
    · simp [c, hx]
    · cases e : f x <;> simp [c, hx, e]
  refine ⟨c, ?_⟩
  intro u v ne eq
  split
  · next hu =>
      have hv := eq.symm.trans hu
      obtain ⟨noEdge, noCommon⟩ := hp u ((blue u).mp hu) v ((blue v).mp hv) ne
      have gt : 1 < G.edist u v := lt_of_not_ge (fun le =>
        (SimpleGraph.edist_le_one_iff_adj_or_eq.mp le).elim noEdge ne)
      have two : 2 ≤ G.edist u v := by
        simpa only [one_add_one_eq_two] using (ENat.add_one_le_iff (by simp)).mpr gt
      refine lt_of_le_of_ne two ?_
      intro e
      obtain ⟨w, hw⟩ := (SimpleGraph.edist_eq_two_iff.mp e.symm).2.2
      exact (G.mem_commonNeighbors.mp hw).elim (noCommon w)
  · next hu =>
      have uB := mt (blue u).mpr hu
      have vB := mt (blue v).mpr (fun hv => hu (eq.trans hv))
      have same : f u = f v := by
        cases eu : f u <;> cases ev : f v <;> first | rfl | simp [c, uB, vB, eu, ev] at eq
      apply lt_of_not_ge
      intro le
      have adj := (SimpleGraph.edist_le_one_iff_adj_or_eq.mp le).resolve_right ne
      exact proper u (by simp [uB]) v (by simp [vB]) adj same
