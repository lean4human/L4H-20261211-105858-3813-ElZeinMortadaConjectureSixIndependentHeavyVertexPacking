import PackingBase
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Pairings and the parity of a minimal obstruction to a two-colouring. -/
namespace Packing
variable {V : Type} [DecidableEq V]

/-- Inserting one vertex counts each new link twice. -/
theorem even_sum {S : Finset V} (R : V → V → Prop) [DecidableRel R]
    (symm : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x) :
    Even (∑ x ∈ S, (S.filter (R x)).card) := by
  let a (x y : V) : ℕ := if R x y then 1 else 0
  have ha (x y : V) : a x y = a y x := by
    simp only [a, show R x y ↔ R y x from ⟨symm x y, symm y x⟩]
  suffices Even (∑ x ∈ S, ∑ y ∈ S, a x y) by
    simpa only [a, Finset.sum_boole, Nat.cast_id] using this
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    have hxx : a x x = 0 := by simp [a, irr x]
    rw [Finset.sum_insert hx, Finset.sum_insert hx, hxx, zero_add]
    have hrow (u : V) : (∑ v ∈ insert x S, a u v) = a x u + ∑ v ∈ S, a u v := by
      rw [Finset.sum_insert hx, ha u x]
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, ← add_assoc]
    exact Even.add ⟨_, rfl⟩ ih

/-- A symmetric loopless relation with a unique partner pairs up the vertices. -/
theorem even_links {S : Finset V} (R : V → V → Prop) (symm : ∀ x y, R x y → R y x)
    (irr : ∀ x, ¬ R x x) (uniq : ∀ x ∈ S, ∃! y, y ∈ S ∧ R x y) : Even S.card := by
  classical
  have h := even_sum (S := S) R symm irr
  have hrow (x : V) (hx : x ∈ S) : (S.filter (R x)).card = 1 := by
    obtain ⟨y, hy, huniq⟩ := uniq x hx
    refine Finset.card_eq_one.mpr ⟨y, ?_⟩
    ext z
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨huniq z, fun e => e.symm ▸ hy⟩
  rw [Finset.sum_congr rfl hrow] at h
  simpa using h

variable {G : SimpleGraph V}

private theorem critical_set {S : Finset V} (bad : ¬ TwoColor G S) :
    ∃ C ⊆ S, ¬ TwoColor G C ∧ ∀ x ∈ C, TwoColor G (C.erase x) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ x ∈ S, TwoColor G (S.erase x)
    · exact ⟨S, Finset.Subset.refl _, bad, h⟩
    push Not at h
    obtain ⟨x, hx, hx'⟩ := h
    obtain ⟨C, hC, hbad, hcrit⟩ := ih _ (Finset.erase_ssubset hx) hx'
    exact ⟨C, hC.trans (Finset.erase_subset _ _), hbad, hcrit⟩

/-- Both colours occur among the neighbours of x, or the colouring extends to x. -/
private theorem both_colors {C : Finset V} (bad : ¬ TwoColor G C) (x : V) (f : V → Bool)
    (proper : ∀ u ∈ C.erase x, ∀ v ∈ C.erase x, G.Adj u v → f u ≠ f v) (b : Bool) :
    ∃ y ∈ C, G.Adj x y ∧ f y = b := by
  by_contra! h
  apply bad
  refine ⟨fun u => if u = x then b else f u, ?_⟩
  intro u hu v hv huv
  by_cases ux : u = x
  · subst u
    simpa [huv.ne.symm] using (h v hv huv).symm
  by_cases vx : v = x
  · subst v
    simpa [ux] using h u hu huv.symm
  simpa [ux, vx] using proper u (Finset.mem_erase.mpr ⟨ux, hu⟩)
    v (Finset.mem_erase.mpr ⟨vx, hv⟩) huv

variable [Fintype V] [DecidableRel G.Adj]

theorem core_degree {B C : Finset V} (h : Hyp G) (hb : Hits G B)
    (hc : Core G B C) {x : V} (hx : x ∈ C) : (C.filter (G.Adj x)).card = 2 := by
  obtain ⟨hxb, y, hy, z, hz, hyz, hxy, hxz⟩ := hc x hx
  have heq : C.filter (G.Adj x) = {y, z} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun hu => hb.two h hxb (hc _ hy).1 (hc _ hz).1 hyz hxy hxz (hc _ hu.1).1 hu.2
    · rintro (rfl | rfl) <;> exact ⟨by assumption, by assumption⟩
  rw [heq, Finset.card_pair hyz]

/-- Count the incidences from each colour class after deleting x. Each class
has exactly one incidence with x. All remaining edges go between the classes. -/
private theorem balanced_colors {B C : Finset V} (h : Hyp G) (hb : Hits G B)
    (hc : Core G B C) (bad : ¬ TwoColor G C) {x : V} (hx : x ∈ C) (f : V → Bool)
    (proper : ∀ u ∈ C.erase x, ∀ v ∈ C.erase x, G.Adj u v → f u ≠ f v) :
    Even (C.erase x).card := by
  let cls (b : Bool) := (C.erase x).filter fun u => f u = b
  let edge (u v : V) : ℕ := if G.Adj u v then 1 else 0
  let wt (A D : Finset V) := ∑ u ∈ A, ∑ v ∈ D, edge u v
  have swap (A D : Finset V) : wt A D = wt D A := by
    unfold wt
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [edge, show G.Adj v u ↔ G.Adj u v from ⟨fun e => e.symm, fun e => e.symm⟩]
  have one (b : Bool) : ∑ v ∈ cls b, edge x v = 1 := by
    obtain ⟨y, hy, hxy, fy⟩ := both_colors bad x f proper b
    obtain ⟨z, hz, hxz, fz⟩ := both_colors bad x f proper (!b)
    have hyz : y ≠ z := by
      rintro rfl
      simp [fy] at fz
    unfold edge
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_eq_one.mpr ⟨y, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hxy.ne.symm, hy⟩, fy⟩, hxy⟩
    intro u hu
    obtain ⟨hu', hxu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu'', fu⟩ := Finset.mem_filter.mp hu'
    rcases hb.two h (hc _ hx).1 (hc _ hy).1 (hc _ hz).1 hyz hxy hxz
      (hc _ (Finset.mem_of_mem_erase hu'')).1 hxu with e | e
    · exact e
    · subst u
      simp [fu] at fz
  have tally (b : Bool) : (cls b).card * 2 = wt (cls b) (cls (!b)) + 1 := by
    have deg : wt (cls b) C = (cls b).card * 2 := by
      apply Finset.sum_const_nat
      intro u hu
      have hu' := Finset.mem_of_mem_erase (Finset.mem_filter.mp hu).1
      simpa only [edge, Finset.sum_boole, Nat.cast_id] using core_degree h hb hc hu'
    have cross : wt (cls b) (C.erase x) = wt (cls b) (cls (!b)) := by
      refine Finset.sum_congr rfl fun u hu => Eq.symm (Finset.sum_subset
        (Finset.filter_subset _ _) ?_)
      intro v hv hnot
      by_cases e : G.Adj u v
      · obtain ⟨hu', fu⟩ := Finset.mem_filter.mp hu
        have ne := proper u hu' v hv e
        have fv : f v = !b := by
          rw [fu] at ne
          exact Bool.eq_not_of_ne ne.symm
        exact (hnot (Finset.mem_filter.mpr ⟨hv, fv⟩)).elim
      · simp [edge, e]
    rw [← deg, ← cross, swap _ C, swap _ (C.erase x), ← one b]
    exact (Finset.sum_erase_add C (fun u => ∑ v ∈ cls b, edge u v) hx).symm
  have hf := tally false
  have ht := tally true
  change (cls false).card * 2 = wt (cls false) (cls true) + 1 at hf
  change (cls true).card * 2 = wt (cls true) (cls false) + 1 at ht
  rw [swap] at ht
  have heq : (cls false).card = (cls true).card := by omega
  have split : (cls false).card + (cls true).card = (C.erase x).card := by
    simpa [cls] using Finset.card_filter_add_card_filter_not (s := C.erase x) (fun u => f u = false)
  exact ⟨(cls true).card, by rw [← split, heq]⟩

theorem odd_core {B : Finset V} (h : Hyp G) (hb : Hits G B)
    (hc : ¬ TwoColor G (Finset.univ \ B)) : ∃ C : Finset V, Core G B C ∧ Odd C.card := by
  obtain ⟨C, hC, bad, crit⟩ := critical_set hc
  have core : Core G B C := by
    intro x hx
    obtain ⟨f, proper⟩ := crit x hx
    obtain ⟨y, hy, hxy, fy⟩ := both_colors bad x f proper false
    obtain ⟨z, hz, hxz, fz⟩ := both_colors bad x f proper true
    refine ⟨(Finset.mem_sdiff.mp (hC hx)).2, y, hy, z, hz, ?_, hxy, hxz⟩
    rintro rfl
    simp [fy] at fz
  refine ⟨C, core, ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact (bad ⟨fun _ => true, by simp⟩).elim
  obtain ⟨f, proper⟩ := crit x hx
  obtain ⟨n, hn⟩ := balanced_colors h hb core bad hx f proper
  exact ⟨n, by rw [← Finset.card_erase_add_one hx, hn, two_mul]⟩

end Packing
