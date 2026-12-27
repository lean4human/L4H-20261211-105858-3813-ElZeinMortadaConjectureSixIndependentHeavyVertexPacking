import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

/-! Local conditions for a packing in a subcubic graph. -/
namespace Packing
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Heavy (v : V) : Prop :=
  G.degree v = 3 ∧ ∀ u, G.Adj v u → G.degree u = 3

structure Hyp : Prop where
  sub : ∀ v, G.degree v ≤ 3
  sat : ∀ u v, Heavy G u → Heavy G v → ¬ G.Adj u v
  tri : ∀ v, G.degree v = 3 → ∃ x y, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v

/-- Blue vertices are neither adjacent nor joined by a two-edge path. -/
def Packed (B : Finset V) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ G.Adj x y ∧ ∀ z, G.Adj x z → ¬ G.Adj y z

def Hits (B : Finset V) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → x ∈ B ∨ y ∈ B ∨ z ∈ B

/-- A set of nonblue vertices with at least two neighbours per vertex inside the set. -/
def Core (B C : Finset V) : Prop :=
  ∀ x ∈ C, x ∉ B ∧ ∃ y ∈ C, ∃ z ∈ C, y ≠ z ∧ G.Adj x y ∧ G.Adj x z

def TwoColor (S : Finset V) : Prop :=
  ∃ f : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

end Packing

namespace Packing
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {B C : Finset V} {x y z u v : V}

/-- Three specified distinct neighbours exhaust a subcubic neighbourhood. -/
theorem Hyp.three (h : Hyp G) (hy : G.Adj x y) (hz : G.Adj x z) (hu : G.Adj x u)
    (hyz : y ≠ z) (hyu : y ≠ u) (hzu : z ≠ u) :
    G.degree x = 3 ∧ ∀ w, G.Adj x w → w = y ∨ w = z ∨ w = u := by
  have sub : ({y, z, u} : Finset V) ⊆ G.neighborFinset x := by
    simp [Finset.insert_subset_iff, hy, hz, hu]
  have eq : ({y, z, u} : Finset V).card = 3 := by
    simp [hyz, hyu, hzu]
  have he := Finset.eq_of_subset_of_card_le sub
    (by rw [eq, G.card_neighborFinset_eq_degree]; exact h.sub x)
  constructor
  · rw [← G.card_neighborFinset_eq_degree, ← he, eq]
  · intro w hw
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (show w ∈ ({y, z, u} : Finset V) by rw [he, G.mem_neighborFinset]; exact hw)

/-- A vertex outside a triangle transversal has at most two neighbours outside it. -/
theorem Hits.two (hb : Hits G B) (h : Hyp G) (hx : x ∉ B)
    (hy : y ∉ B) (hz : z ∉ B) (hyz : y ≠ z) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hu : u ∉ B) (hxu : G.Adj x u) : u = y ∨ u = z := by
  by_contra! he
  obtain ⟨hd, hall⟩ := h.three hxy hxz hxu hyz he.1.symm he.2.symm
  have out : ∀ w, G.Adj x w → w ∉ B := by
    intro w hw
    rcases hall w hw with rfl | rfl | rfl <;> assumption
  obtain ⟨a, b, ha, hab, hb'⟩ := h.tri x hd
  exact (hb x a b ha hab hb').elim hx (fun hp => hp.elim (out a ha) (out b hb'.symm))

theorem Core.closed (hc : Core G B C) (h : Hyp G) (hb : Hits G B)
    (hx : x ∈ C) (hxy : G.Adj x y) : y ∈ C ∨ y ∈ B := by
  by_cases hy : y ∈ B
  · exact Or.inr hy
  obtain ⟨hx', u, hu, v, hv, huv, hxu, hxv⟩ := hc x hx
  rcases hb.two h hx' (hc u hu).1 (hc v hv).1 huv hxu hxv hy hxy with rfl | rfl
  · exact Or.inl hu
  · exact Or.inl hv

end Packing
