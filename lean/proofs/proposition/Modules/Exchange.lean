import PackingBase

/-!
A core consists of whole degree-two components of the graph off the packing.
A blue vertex touching a core lies on a triangle with precisely two core vertices.
-/
namespace Packing
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {B C : Finset V} {x y z u v : V}

theorem Core.deg (hc : Core G B C) (h : Hyp G) (hx : x ∈ C)
    (hz : z ∈ B) (hxz : G.Adj x z) : G.degree x = 3 := by
  obtain ⟨_, a, ha, b, hb, hab, ha', hb'⟩ := hc x hx
  exact (h.three ha' hb' hxz hab (fun e => (hc a ha).1 (e.symm ▸ hz))
    (fun e => (hc b hb).1 (e.symm ▸ hz))).1

omit [DecidableEq V] in
theorem Core.blue (hc : Core G B C) (h : Hyp G) (hb : Hits G B)
    (hx : x ∈ C) (hd : G.degree x = 3) : ∃ z ∈ B, G.Adj x z := by
  obtain ⟨a, b, ha, hab, hb'⟩ := h.tri x hd
  rcases hb x a b ha hab hb' with h' | h' | h'
  · exact ((hc x hx).1 h').elim
  · exact ⟨a, h', ha⟩
  · exact ⟨b, h', hb'.symm⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Packed.unique (hp : Packed G B) (hz : z ∈ B) (hu : u ∈ B)
    (hxz : G.Adj x z) (hxu : G.Adj x u) : u = z := by
  by_contra ne
  exact (hp u hu z hz ne).2 x hxu.symm hxz.symm

theorem Core.partner (hc : Core G B C) (h : Hyp G) (hb : Hits G B) (hp : Packed G B)
    (hx : x ∈ C) (hz : z ∈ B) (hxz : G.Adj x z) :
    ∃ y ∈ C, G.Adj x y ∧ G.Adj z y := by
  have aux : ∀ a b, G.Adj x a → G.Adj a b → G.Adj x b → a ∈ B →
      ∃ y ∈ C, G.Adj x y ∧ G.Adj z y := by
    intro a b ha hab hb' ha'
    have := hp.unique hz ha' hxz ha
    subst a
    exact ⟨b, (hc.closed h hb hx hb').resolve_right
      (fun h' => (hp _ hz b h' hab.ne).1 hab), hb', hab⟩
  obtain ⟨a, b, ha, hab, hb'⟩ := h.tri x (hc.deg h hx hz hxz)
  rcases hb x a b ha hab hb' with h' | h' | h'
  · exact ((hc x hx).1 h').elim
  · exact aux a b ha hab hb'.symm h'
  · exact aux b a hb'.symm hab.symm ha h'

/-- A blue vertex with three core neighbours would be heavy. One of its
neighbours would also be heavy, since each has a partner among the three. -/
theorem Core.pair (hc : Core G B C) (h : Hyp G) (hb : Hits G B) (hp : Packed G B)
    (hz : z ∈ B) (hx : x ∈ C) (hy : y ∈ C) (hxy : G.Adj x y)
    (hzx : G.Adj z x) (hzy : G.Adj z y) (hu : u ∈ C) (hzu : G.Adj z u) :
    u = x ∨ u = y := by
  by_contra! hn
  obtain ⟨dz, az⟩ := h.three hzx hzy hzu hxy.ne hn.1.symm hn.2.symm
  have dx := hc.deg h hx hz hzx.symm
  have dy := hc.deg h hy hz hzy.symm
  have du := hc.deg h hu hz hzu.symm
  have heavy : Heavy G z := by
    refine ⟨dz, fun w hw => ?_⟩
    rcases az w hw with rfl | rfl | rfl <;> assumption
  obtain ⟨w, _, huw, hzw⟩ := hc.partner h hb hp hu hz hzu.symm
  rcases az w hzw with rfl | rfl | rfl
  · refine h.sat z _ heavy ⟨dx, ?_⟩ hzx
    intro a ha
    rcases (h.three hzx.symm hxy huw.symm hzy.ne hzu.ne hn.2.symm).2 a ha with
      rfl | rfl | rfl <;> assumption
  · refine h.sat z _ heavy ⟨dy, ?_⟩ hzy
    intro a ha
    rcases (h.three hzy.symm hxy.symm huw.symm hzx.ne hzu.ne hn.1.symm).2 a ha with
      rfl | rfl | rfl <;> assumption
  · exact huw.ne rfl

/-- Join two adjacent core vertices if their triangle has a blue vertex. -/
def Link (G : SimpleGraph V) (B : Finset V) (x y : V) : Prop :=
  G.Adj x y ∧ ∃ z ∈ B, G.Adj z x ∧ G.Adj z y

theorem Core.links (hc : Core G B C) (h : Hyp G) (hb : Hits G B) (hp : Packed G B)
    (hx : x ∈ C) (dx : G.degree x = 3) : ∃! y, y ∈ C ∧ Link G B x y := by
  obtain ⟨z, hz, hxz⟩ := hc.blue h hb hx dx
  obtain ⟨y, hy, hxy, hzy⟩ := hc.partner h hb hp hx hz hxz
  refine ⟨y, ⟨hy, hxy, z, hz, hxz.symm, hzy⟩, ?_⟩
  rintro u ⟨hu, hxu, v, hv, hvx, hvu⟩
  have ev := hp.unique hz hv hxz hvx.symm
  subst v
  exact (hc.pair h hb hp hz hx hy hxy hxz.symm hzy hu hvu).resolve_left hxu.ne'

omit [Fintype V] [DecidableRel G.Adj] in
/-- A packing extends by any vertex far enough from its members. -/
theorem Packed.add (hp : Packed G B)
    (far : ∀ u ∈ B, ¬ G.Adj x u ∧ ∀ w, G.Adj x w → ¬ G.Adj u w) :
    Packed G (insert x B) := by
  intro a ha b hb ne
  rcases Finset.mem_insert.mp ha with ea | ha'
  · subst a
    exact far b ((Finset.mem_insert.mp hb).resolve_left ne.symm)
  rcases Finset.mem_insert.mp hb with eb | hb'
  · subst b
    exact ⟨fun e => (far a ha').1 e.symm, fun w e f => (far a ha').2 w f e⟩
  · exact hp a ha' b hb' ne

/-- A low-degree vertex whose neighbours are all low can simply be added. -/
theorem Core.add (hc : Core G B C) (h : Hyp G) (hb : Hits G B) (hp : Packed G B)
    (hx : x ∈ C) (dx : G.degree x ≠ 3)
    (low : ∀ u, G.Adj x u → G.degree u ≠ 3) :
    Packed G (insert x B) ∧ Hits G (insert x B) := by
  constructor
  · apply hp.add
    intro u hu
    refine ⟨fun e => dx (hc.deg h hx hu e), ?_⟩
    intro w hw huw
    have hwC := (hc.closed h hb hx hw).resolve_right (fun hwB => dx (hc.deg h hx hwB hw))
    exact low w hw (hc.deg h hwC hu huw.symm)
  · intro a b c hab hbc hca
    rcases hb a b c hab hbc hca with h' | h' | h'
    · exact .inl (Finset.mem_insert_of_mem h')
    · exact .inr (.inl (Finset.mem_insert_of_mem h'))
    · exact .inr (.inr (Finset.mem_insert_of_mem h'))

/-- Move the blue vertex z of a triangle to x. The other neighbour v of x
in the core has low degree, so the move respects the distance requirement. -/
theorem Core.swap_packed (hc : Core G B C) (h : Hyp G) (hp : Packed G B)
    (hz : z ∈ B) (hy : y ∈ C) (hv : v ∈ C) (dv : G.degree v ≠ 3)
    (hxy : G.Adj x y) (hxv : G.Adj x v) (hzx : G.Adj z x) (hzy : G.Adj z y) :
    Packed G (insert x (B.erase z)) := by
  have hp' : Packed G (B.erase z) := fun a ha b hb =>
    hp a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
  apply hp'.add
  intro u hu
  obtain ⟨huz, huB⟩ := Finset.mem_erase.mp hu
  refine ⟨fun e => huz (hp.unique hz huB hzx.symm e), ?_⟩
  have hyv : y ≠ v := fun e => dv (e ▸ hc.deg h hy hz hzy.symm)
  have hvz : v ≠ z := fun e => (hc v hv).1 (e.symm ▸ hz)
  intro w hxw huw
  rcases (h.three hxy hxv hzx.symm hyv hzy.ne' hvz).2 w hxw with rfl | rfl | rfl
  · exact huz (hp.unique hz huB hzy.symm huw.symm)
  · exact dv (hc.deg h hv huB huw.symm)
  · exact (hp u huB _ hz huz).1 huw

/-- Every triangle through z also contains x. Indeed, a different one
avoiding x would have to use y and a third core neighbour of z. -/
theorem Core.swap_hits (hc : Core G B C) (h : Hyp G) (hb : Hits G B) (hp : Packed G B)
    (hz : z ∈ B) (hx : x ∈ C) (hy : y ∈ C) (hxy : G.Adj x y)
    (hzx : G.Adj z x) (hzy : G.Adj z y) :
    Hits G (insert x (B.erase z)) := by
  have other : ∀ w, G.Adj z w → G.Adj y w → w = x := by
    intro w hzw hyw
    have hw := (hc.closed h hb hy hyw).resolve_right (fun hw => (hp z hz w hw hzw.ne).1 hzw)
    exact (hc.pair h hb hp hz hx hy hxy hzx hzy hw hzw).resolve_right hyw.ne'
  have through : ∀ a b, G.Adj z a → G.Adj a b → G.Adj b z → a = x ∨ b = x := by
    intro a b ha hab hbt
    by_contra! hn
    rcases (h.three hzx ha hbt.symm hn.1.symm hn.2.symm hab.ne).2 y hzy with e | e | e
    · exact hxy.ne' e
    · subst a
      exact hn.2 (other b hbt.symm hab)
    · subst b
      exact hn.1 (other a ha hab.symm)
  intro a b c hab hbc hca
  simp only [Finset.mem_insert, Finset.mem_erase]
  rcases hb a b c hab hbc hca with ha | hb' | hc'
  · by_cases e : a = z
    · subst a
      exact .inr ((through b c hab hbc hca).imp Or.inl Or.inl)
    · exact .inl (.inr ⟨e, ha⟩)
  · by_cases e : b = z
    · subst b
      rcases through c a hbc hca hab with e | e
      · exact .inr (.inr (.inl e))
      · exact .inl (.inl e)
    · exact .inr (.inl (.inr ⟨e, hb'⟩))
  · by_cases e : c = z
    · subst c
      rcases through a b hca hab hbc with e | e
      · exact .inl (.inl e)
      · exact .inr (.inl (.inl e))
    · exact .inr (.inr (.inr ⟨e, hc'⟩))

end Packing
