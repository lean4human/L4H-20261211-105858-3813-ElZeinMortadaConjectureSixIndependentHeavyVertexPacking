import PackingBase
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max

/-!
Choose a maximal family of vertex-disjoint triangles. A representative
of a triangle must also meet all triangles touching it. We give each
possible choice a vertex label. Hall's theorem lets us make the labels
distinct, and this prevents common neighbours of the representatives.
-/

namespace Packing
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T U : Finset V} {x y z : V}

private structure Tri (G : SimpleGraph V) (T : Finset V) : Prop where
  size : T.card = 3
  edge : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y

private def countIn (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) : ℕ :=
  (G.neighborFinset x ∩ T).card

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma Tri.pair (t : Tri G T) : ∃ x ∈ T, ∃ y ∈ T, x ≠ y :=
  one_lt_card.mp (by rw [t.size]; decide)

private lemma Tri.inside (t : Tri G T) (hx : x ∈ T) : countIn G T x = 2 := by
  have eq : G.neighborFinset x ∩ T = T.erase x := by
    ext y
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_erase]
    exact ⟨fun h => ⟨h.1.ne.symm, h.2⟩, fun h => ⟨t.edge x hx y h.2 h.1.symm, h.2⟩⟩
  rw [countIn, eq, card_erase_of_mem hx, t.size]

/-- A third neighbour of a triangle vertex exhausts the neighbourhood. -/
private lemma Tri.outside (t : Tri G T) (h : Hyp G) (hx : x ∈ T)
    (hxy : G.Adj x y) (hy : y ∉ T) :
    G.degree x = 3 ∧ ∀ z, G.Adj x z → z ∈ T ∨ z = y := by
  have sub : insert y (G.neighborFinset x ∩ T) ⊆ G.neighborFinset x := by
    exact insert_subset ((G.mem_neighborFinset _ _).mpr hxy) inter_subset_left
  have card : (insert y (G.neighborFinset x ∩ T)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hy])]
    exact congrArg Nat.succ (t.inside hx)
  have eq := eq_of_subset_of_card_le sub
    (by rw [card, G.card_neighborFinset_eq_degree]; exact h.sub _)
  constructor
  · rw [← G.card_neighborFinset_eq_degree, ← eq, card]
  · intro z hz
    have hz' := (G.mem_neighborFinset _ _).mpr hz
    rw [← eq, mem_insert, mem_inter] at hz'
    exact hz'.elim Or.inr (fun a => Or.inl a.2)

/-- A fourth vertex joined to the whole triangle would give adjacent heavy vertices. -/
private lemma Tri.noFourth (t : Tri G T) (h : Hyp G) (hx : x ∉ T)
    (all : ∀ y ∈ T, G.Adj x y) : False := by
  have sub : T ⊆ G.neighborFinset x := fun y hy =>
    (G.mem_neighborFinset _ _).mpr (all y hy)
  have dx : G.degree x = 3 := by
    have lo := card_le_card sub
    rw [t.size, G.card_neighborFinset_eq_degree] at lo
    exact le_antisymm (h.sub _) lo
  have heavy : ∀ y ∈ T, Heavy G y := by
    intro y hy
    obtain ⟨dy, n⟩ := t.outside h hy (all y hy).symm hx
    refine ⟨dy, fun z hz => ?_⟩
    rcases n z hz with hz' | rfl
    · exact (t.outside h hz' (all z hz').symm hx).1
    · exact dx
  obtain ⟨a, ha, b, hb, hab⟩ := t.pair
  exact h.sat _ _ (heavy _ ha) (heavy _ hb) (t.edge _ ha _ hb hab)

private lemma Tri.overlap (t : Tri G T) (h : Hyp G) (u : Tri G U)
    (touch : ¬Disjoint T U) (ne : U ≠ T) :
    ∃ z ∉ T, 2 ≤ countIn G T z ∧ ∀ x ∈ T, G.Adj x z → x ∈ U := by
  have notSub : ¬ U ⊆ T := fun s =>
    ne (eq_of_subset_of_card_le s (by rw [t.size, u.size]))
  obtain ⟨z, hz, hz'⟩ := not_subset.mp notSub
  obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.mp touch
  have vz := u.edge v hv' z hz (ne_of_mem_of_not_mem hv hz')
  have cover : ∀ w ∈ U, w ∈ T ∨ w = z := by
    intro w hw
    by_cases e : v = w
    · exact Or.inl (e ▸ hv)
    · exact (t.outside h hv vz hz').2 _ (u.edge v hv' w hw e)
  refine ⟨z, hz', ?_, ?_⟩
  · rw [← u.inside hz]
    apply card_le_card
    intro w hw
    obtain ⟨ha, hb⟩ := mem_inter.mp hw
    exact mem_inter.mpr ⟨ha, (cover w hb).resolve_right
      ((G.mem_neighborFinset _ _).mp ha).ne.symm⟩
  · intro x hx hxz
    by_contra out
    apply u.noFourth h out
    intro w hw
    rcases cover w hw with hw' | rfl
    · exact t.edge x hx w hw' (ne_of_mem_of_not_mem hw out).symm
    · exact hxz

private lemma Tri.uniqueOutside (t : Tri G T) (h : Hyp G)
    (hy : y ∉ T) (hz : z ∉ T)
    (ny : 2 ≤ countIn G T y) (nz : 2 ≤ countIn G T z) : y = z := by
  have common : ¬Disjoint (G.neighborFinset y ∩ T) (G.neighborFinset z ∩ T) := by
    intro d
    have le := card_le_card (union_subset
      (show G.neighborFinset y ∩ T ⊆ T from inter_subset_right)
      (show G.neighborFinset z ∩ T ⊆ T from inter_subset_right))
    rw [card_union_of_disjoint d, t.size] at le
    unfold countIn at ny nz
    omega
  obtain ⟨v, hvy, hvz⟩ := not_disjoint_iff.mp common
  simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hvy hvz
  exact ((t.outside h hvy.2 hvz.1.symm hz).2 y hvy.1.symm).resolve_left hy

/-- At most one neighbour of a representative can lack two neighbours
in its triangle. If there is one, it has low degree and is the label. -/
private structure Choice (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (x r : V) : Prop where
  mem : x ∈ T
  meets : ∀ U, Tri G U → ¬Disjoint T U → x ∈ U
  near : ∀ z, G.Adj x z → 2 ≤ countIn G T z ∨ (G.degree z ≤ 2 ∧ z = r)
  label : 0 < countIn G T r ∧ (2 ≤ countIn G T r ∨ G.degree r ≤ 2)

private def Available (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (r : V) : Prop :=
  ∃ x, Choice G T x r

private def TwoLabels (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Prop :=
  ∃ a b, a ≠ b ∧ Available G T a ∧ Available G T b

private lemma Tri.fixed (t : Tri G T) (hx : x ∈ T)
    (hit : ∀ U, Tri G U → ¬Disjoint T U → x ∈ U)
    (near : ∀ z, G.Adj x z → 2 ≤ countIn G T z) : TwoLabels G T := by
  have avail : ∀ r ∈ T, Available G T r := by
    intro r hr
    exact ⟨x, hx, hit, fun z hz => Or.inl (near z hz), by rw [t.inside hr]; decide,
      Or.inl (t.inside hr).ge⟩
  obtain ⟨a, ha, b, hb, ne⟩ := t.pair
  exact ⟨a, b, ne, avail a ha, avail b hb⟩

private lemma Tri.shared (t : Tri G T) (h : Hyp G)
    (hz : z ∉ T) (nz : 2 ≤ countIn G T z) : TwoLabels G T := by
  obtain ⟨x, hx, _, _, _⟩ := one_lt_card.mp nz
  simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hx
  refine t.fixed hx.2 ?_ ?_
  · intro U u touch
    by_cases e : U = T
    · exact e.symm ▸ hx.2
    obtain ⟨y, hy, ny, all⟩ := t.overlap h u touch e
    rw [t.uniqueOutside h hy hz ny nz] at all
    exact all x hx.2 hx.1.symm
  · intro w hw
    rcases (t.outside h hx.2 hx.1.symm hz).2 w hw with hw' | rfl
    · exact (t.inside hw').ge
    · exact nz

private lemma Tri.lightPair (t : Tri G T) (h : Hyp G) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬Heavy G x ∧ ¬Heavy G y := by
  by_cases anyHeavy : ∃ z ∈ T, Heavy G z
  · obtain ⟨z, hz, heavy⟩ := anyHeavy
    have light : ∀ w ∈ T.erase z, ¬Heavy G w := by
      intro w hw hw'
      obtain ⟨ne, mem⟩ := mem_erase.mp hw
      exact h.sat w z hw' heavy (t.edge w mem z hz ne)
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp
      (show 1 < (T.erase z).card by rw [card_erase_of_mem hz, t.size]; decide)
    exact ⟨x, (mem_erase.mp hx).2, y, (mem_erase.mp hy).2, ne, light _ hx, light _ hy⟩
  · obtain ⟨x, hx, y, hy, ne⟩ := t.pair
    exact ⟨x, hx, y, hy, ne, fun a => anyHeavy ⟨x, hx, a⟩, fun a => anyHeavy ⟨y, hy, a⟩⟩

private lemma count_pos (hx : x ∈ T) (ha : G.Adj x z) : 0 < countIn G T z :=
  card_pos.mpr ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha.symm, hx⟩⟩

/-- In an isolated triangle of cubic vertices, two non-heavy vertices
have distinct low-degree neighbours outside the triangle. -/
private lemma Tri.cubic (t : Tri G T) (h : Hyp G)
    (isolated : ∀ z ∉ T, ¬2 ≤ countIn G T z)
    (same : ∀ U, Tri G U → ¬Disjoint T U → U = T)
    (deg : ∀ x ∈ T, G.degree x = 3) : TwoLabels G T := by
  have get : ∀ x ∈ T, ¬Heavy G x → ∃ r ∉ T, G.Adj x r ∧ Available G T r := by
    intro x hx light
    have neg : ¬∀ z, G.Adj x z → G.degree z = 3 := fun all => light ⟨deg _ hx, all⟩
    push Not at neg
    obtain ⟨r, hr, ne⟩ := neg
    have out : r ∉ T := fun h' => ne (deg r h')
    have low : G.degree r ≤ 2 := by
      have := h.sub r
      omega
    refine ⟨r, out, hr, x, hx, ?_, ?_, count_pos hx hr, Or.inr low⟩
    · intro U u meet
      rw [same U u meet]
      exact hx
    · intro z hz
      rcases (t.outside h hx hr out).2 z hz with hz' | eq
      · exact Or.inl (t.inside hz').ge
      · exact Or.inr ⟨eq.symm ▸ low, eq⟩
  obtain ⟨x, hx, y, hy, ne, lx, ly⟩ := t.lightPair h
  obtain ⟨a, ha, hxa, ca⟩ := get x hx lx
  obtain ⟨b, _, hyb, cb⟩ := get y hy ly
  refine ⟨a, b, ?_, ca, cb⟩
  rintro rfl
  exact isolated a ha (one_lt_card.mpr ⟨x,
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxa.symm, hx⟩, y,
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hyb.symm, hy⟩, ne⟩)

private lemma Tri.labels (t : Tri G T) (h : Hyp G) : TwoLabels G T := by
  by_cases extra : ∃ z ∉ T, 2 ≤ countIn G T z
  · obtain ⟨z, hz, nz⟩ := extra
    exact t.shared h hz nz
  push Not at extra
  have same : ∀ U, Tri G U → ¬Disjoint T U → U = T := by
    intro U u touch
    by_contra ne
    obtain ⟨z, hz, nz, _⟩ := t.overlap h u touch ne
    exact (extra z hz).not_ge nz
  by_cases deg : ∀ x ∈ T, G.degree x = 3
  · exact t.cubic h (fun z hz => (extra z hz).not_ge) same deg
  push Not at deg
  obtain ⟨x, hx, ne⟩ := deg
  refine t.fixed hx ?_ ?_
  · intro U u meet
    rw [same U u meet]
    exact hx
  · intro z hz
    by_cases hz' : z ∈ T
    · exact (t.inside hz').ge
    · exact False.elim (ne (t.outside h hx hz hz').1)

private lemma count_sum_le (d : Disjoint T U) (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) :
    countIn G T z + countIn G U z ≤ G.degree z := by
  have sep : Disjoint (G.neighborFinset z ∩ T) (G.neighborFinset z ∩ U) :=
    d.mono inter_subset_right inter_subset_right
  rw [countIn, countIn, ← card_union_of_disjoint sep, ← G.card_neighborFinset_eq_degree]
  exact card_le_card (union_subset inter_subset_left inter_subset_left)

/-- Two representatives with distinct labels cannot be adjacent or
share a neighbour. A shared neighbour would use up both labels. -/
private lemma Choice.separate {r s : V} (a : Choice G T x r) (b : Choice G U y s)
    (h : Hyp G) (u : Tri G U) (d : Disjoint T U) (ne : r ≠ s) :
    ¬G.Adj x y ∧ ∀ z, G.Adj x z → ¬G.Adj y z := by
  constructor
  · intro e
    have c := count_sum_le d G y
    have c' := count_pos a.mem e
    have low := h.sub y
    rw [u.inside b.mem] at c
    rcases a.near y e with lt | ⟨lt, _⟩ <;> omega
  · intro z ex ey
    have c := count_sum_le d G z
    have cx := count_pos a.mem ex
    have cy := count_pos b.mem ey
    have low := h.sub z
    rcases a.near z ex with nx | ⟨nx, rfl⟩
    · rcases b.near z ey with ny | ⟨ny, _⟩ <;> omega
    · rcases b.near z ey with ny | ⟨_, eq⟩
      · omega
      · exact ne eq

private structure Family (G : SimpleGraph V) (F : Finset (Finset V)) : Prop where
  tri : ∀ T ∈ F, Tri G T
  sep : ∀ T ∈ F, ∀ U ∈ F, T ≠ U → Disjoint T U

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma maximalFamily (G : SimpleGraph V) :
    ∃ F, Family G F ∧ ∀ U, Tri G U → ∃ T ∈ F, ¬Disjoint T U := by
  classical
  have empty : Family G ∅ := by constructor <;> simp
  obtain ⟨F, hf, maxF⟩ := (univ.filter (Family G)).exists_max_image card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, empty⟩⟩
  have fam := (mem_filter.mp hf).2
  refine ⟨F, fam, ?_⟩
  intro U u
  by_contra! disj
  have out : U ∉ F := by
    intro mem
    obtain ⟨x, hx, _⟩ := u.pair
    exact disjoint_left.mp (disj U mem) hx hx
  have bigger : Family G (insert U F) := by
    constructor
    · intro T ht
      rcases mem_insert.mp ht with rfl | ht'
      · exact u
      · exact fam.tri T ht'
    · intro T ht R hr ne
      rcases mem_insert.mp ht with rfl | ht'
      · rcases mem_insert.mp hr with rfl | hr'
        · exact False.elim (ne rfl)
        · exact (disj R hr').symm
      · rcases mem_insert.mp hr with rfl | hr'
        · exact disj T ht'
        · exact fam.sep T ht' R hr' ne
  have b := maxF _ (mem_filter.mpr ⟨mem_univ _, bigger⟩)
  rw [card_insert_of_notMem out] at b
  exact Nat.not_succ_le_self _ b

variable {F : Finset (Finset V)}

/-- Each label is available to at most two family members. A low-degree
label needs one neighbour per member, and a cubic label needs two. -/
private lemma Family.capacity (fam : Family G F) (h : Hyp G) (r : V)
    (s : Finset F) (hs : ∀ T ∈ s, Available G T.val r) : s.card ≤ 2 := by
  let m := if G.degree r ≤ 2 then 1 else 2
  let R : F → V → Prop := fun T v => v ∈ T.val
  have many : ∀ T ∈ s, m ≤ ((G.neighborFinset r).bipartiteAbove R T).card := by
    intro T ht
    obtain ⟨x, c⟩ := hs T ht
    have eq : (G.neighborFinset r).bipartiteAbove R T = G.neighborFinset r ∩ T.val := by
      ext v
      rw [mem_bipartiteAbove, mem_inter]
    rw [eq]
    change m ≤ countIn G T.val r
    unfold m
    split
    · exact c.label.1
    · exact c.label.2.resolve_right (by assumption)
  have few : ∀ v ∈ G.neighborFinset r, (s.bipartiteBelow R v).card ≤ 1 := by
    intro v _
    apply card_le_one.mpr
    intro T ht U hu
    by_contra ne
    have dis := fam.sep _ T.property _ U.property (fun eq => ne (Subtype.ext eq))
    exact disjoint_left.mp dis ((mem_bipartiteBelow R).mp ht).2
      ((mem_bipartiteBelow R).mp hu).2
  have bounds := card_mul_le_card_mul R many few
  rw [G.card_neighborFinset_eq_degree, mul_one] at bounds
  have := h.sub r
  unfold m at bounds
  split at bounds <;> omega

private lemma Family.matching (fam : Family G F) (h : Hyp G) :
    ∃ f : F → V, Function.Injective f ∧ ∀ T : F, Available G T.val (f T) := by
  classical
  let labels : F → Finset V := fun T => univ.filter (Available G T.val)
  have hall : ∀ s : Finset F, s.card ≤ (s.biUnion labels).card := by
    intro s
    let R : F → V → Prop := fun T v => v ∈ labels T
    have many : ∀ T ∈ s, 2 ≤ ((s.biUnion labels).bipartiteAbove R T).card := by
      intro T ht
      have mem : ∀ v, Available G T.val v → v ∈ (s.biUnion labels).bipartiteAbove R T := by
        intro v hv
        have a : v ∈ labels T := mem_filter.mpr ⟨mem_univ _, hv⟩
        exact (mem_bipartiteAbove R).mpr ⟨mem_biUnion.mpr ⟨T, ht, a⟩, a⟩
      obtain ⟨a, b, ne, ha, hb⟩ := (fam.tri _ T.property).labels h
      exact one_lt_card.mpr ⟨a, mem a ha, b, mem b hb, ne⟩
    have few : ∀ v ∈ s.biUnion labels, (s.bipartiteBelow R v).card ≤ 2 := by
      intro v _
      apply fam.capacity h
      intro T ht
      have a : v ∈ labels T := ((mem_bipartiteBelow R).mp ht).2
      exact (mem_filter.mp a).2
    have bound := card_mul_le_card_mul R many few
    omega
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' labels).mp hall
  exact ⟨f, inj, fun T => (mem_filter.mp (hf T)).2⟩

omit [Fintype V] [DecidableRel G.Adj] in
private lemma triangleOfEdges (xy : G.Adj x y) (yz : G.Adj y z) (zx : G.Adj z x) :
    Tri G {x, y, z} := by
  constructor
  · simp [xy.ne, yz.ne, zx.ne.symm]
  · intro a ha b hb ne
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact False.elim (ne rfl) | assumption | exact xy.symm | exact yz.symm | exact zx.symm

/-- A distance-three packing meeting every triangle. -/
theorem transversal (h : Hyp G) : ∃ B : Finset V, Packed G B ∧ Hits G B := by
  obtain ⟨F, fam, maximal⟩ := maximalFamily G
  obtain ⟨f, inj, labels⟩ := fam.matching h
  unfold Available at labels
  choose pick choice using labels
  refine ⟨univ.image pick, ?_, ?_⟩
  · intro x hx y hy ne
    obtain ⟨T, _, rfl⟩ := mem_image.mp hx
    obtain ⟨U, _, rfl⟩ := mem_image.mp hy
    have diff : T ≠ U := fun eq => ne (congrArg pick eq)
    exact (choice T).separate (choice U) h (fam.tri _ U.property)
      (fam.sep _ T.property _ U.property (fun eq => diff (Subtype.ext eq)))
      (fun eq => diff (inj eq))
  · intro x y z xy yz zx
    have tri := triangleOfEdges xy yz zx
    obtain ⟨T, ht, touch⟩ := maximal _ tri
    let t : F := ⟨T, ht⟩
    have mem := (choice t).meets _ tri touch
    have hit : pick t ∈ univ.image pick := mem_image.mpr ⟨t, mem_univ _, rfl⟩
    simp only [mem_insert, mem_singleton] at mem
    rcases mem with eq | eq | eq
    · exact Or.inl (eq ▸ hit)
    · exact Or.inr (Or.inl (eq ▸ hit))
    · exact Or.inr (Or.inr (eq ▸ hit))

end Packing
