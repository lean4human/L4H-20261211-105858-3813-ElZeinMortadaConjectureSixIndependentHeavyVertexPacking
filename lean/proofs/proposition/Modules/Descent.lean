import Exchange
import OddCore
import Transversal

/-!
A swap removes a core and creates none. Counting all cores therefore gives
a finite descent, without having to put an order on the cycles.
-/
namespace Packing
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {B C D : Finset V} {x y z : V}

/-- If the old blue vertex z were in a new core D, just one edge would
leave C ∩ D inside D, namely yz. This contradicts the degree sum formula. -/
theorem Core.swap_excludes (hc : Core G B C) (h : Hyp G) (hb : Hits G B) (hp : Packed G B)
    (hz : z ∈ B) (hx : x ∈ C) (hy : y ∈ C) (hxy : G.Adj x y)
    (hzx : G.Adj z x) (hzy : G.Adj z y) (hd : Core G (insert x (B.erase z)) D) :
    z ∉ D := by
  intro hzd
  have hb' := hc.swap_hits h hb hp hz hx hy hxy hzx hzy
  have hy' : y ∉ insert x (B.erase z) := by
    simp [hxy.ne', (hc y hy).1]
  let S := C ∩ D
  have hys : y ∈ S := Finset.mem_inter.mpr
    ⟨hy, (hd.closed h hb' hzd hzy).resolve_right hy'⟩
  have local_eq (u : V) (hu : u ∈ S) :
      S.filter (G.Adj u) = (D.filter (G.Adj u)).erase z := by
    ext w
    simp only [S, Finset.mem_filter, Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hw, hw'⟩, e⟩
      exact ⟨fun a => (hc w hw).1 (a.symm ▸ hz), hw', e⟩
    · rintro ⟨ne, hw, e⟩
      have hw' := (hc.closed h hb (Finset.mem_inter.mp hu).1 e).resolve_right
        (fun hwB => (hd w hw).1 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne, hwB⟩)))
      exact ⟨⟨hw', hw⟩, e⟩
  have dy : (S.filter (G.Adj y)).card = 1 := by
    rw [local_eq y hys, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hzd, hzy.symm⟩),
      core_degree h hb' hd (Finset.mem_inter.mp hys).2]
  have du (u : V) (hu : u ∈ S.erase y) : (S.filter (G.Adj u)).card = 2 := by
    obtain ⟨nuy, hus⟩ := Finset.mem_erase.mp hu
    obtain ⟨huC, huD⟩ := Finset.mem_inter.mp hus
    have nz : z ∉ D.filter (G.Adj u) := by
      intro a
      have e := (hc.pair h hb hp hz hx hy hxy hzx hzy huC
        (Finset.mem_filter.mp a).2.symm).resolve_right nuy
      exact (hd u huD).1 (Finset.mem_insert.mpr (.inl e))
    rw [local_eq u hus, Finset.erase_eq_of_notMem nz, core_degree h hb' hd huD]
  obtain ⟨m, hm⟩ := even_sum (S := S) G.Adj (fun _ _ e => e.symm) (fun _ => G.irrefl)
  rw [← Finset.sum_erase_add S _ hys, dy, Finset.sum_const_nat du] at hm
  omega

/-- A core of odd size can be destroyed without creating any new core. -/
theorem Core.improve (hc : Core G B C) (h : Hyp G) (hb : Hits G B) (hp : Packed G B)
    (odd : Odd C.card) :
    ∃ A : Finset V, Packed G A ∧ Hits G A ∧ ¬ Core G A C ∧
      ∀ D, Core G A D → Core G B D := by
  have low : ∃ v ∈ C, G.degree v ≠ 3 := by
    by_contra! all
    have ev : Even C.card := by
      apply even_links (Link G B)
      · rintro a b ⟨e, w, hw, hwa, hwb⟩
        exact ⟨e.symm, w, hw, hwb, hwa⟩
      · exact fun _ l => G.irrefl l.1
      · exact fun u hu => hc.links h hb hp hu (all u hu)
    obtain ⟨m, hm⟩ := odd
    obtain ⟨n, hn⟩ := ev
    omega
  obtain ⟨v, hv, dv⟩ := low
  by_cases high : ∃ x, G.Adj v x ∧ G.degree x = 3
  · obtain ⟨a, hva, da⟩ := high
    have ha := (hc.closed h hb hv hva).resolve_right (fun ha => dv (hc.deg h hv ha hva))
    obtain ⟨b, hbB, hab⟩ := hc.blue h hb ha da
    obtain ⟨w, hw, haw, hbw⟩ := hc.partner h hb hp ha hbB hab
    refine ⟨insert a (B.erase b), hc.swap_packed h hp hbB hw hv dv haw hva.symm hab.symm hbw,
      hc.swap_hits h hb hp hbB ha hw haw hab.symm hbw, ?_, ?_⟩
    · exact fun bad => (bad a ha).1 (Finset.mem_insert_self _ _)
    · intro D hd u hu
      have nb := hc.swap_excludes h hb hp hbB ha hw haw hab.symm hbw hd
      exact ⟨fun huB => (hd u hu).1 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun e => nb (e ▸ hu), huB⟩)), (hd u hu).2⟩
  · push Not at high
    obtain ⟨hp', hb'⟩ := hc.add h hb hp hv dv high
    refine ⟨insert v B, hp', hb', fun bad => (bad v hv).1 (Finset.mem_insert_self _ _), ?_⟩
    exact fun D hd u hu => ⟨fun huB => (hd u hu).1 (Finset.mem_insert_of_mem huB), (hd u hu).2⟩

/-- Minimise the number of cores over triangle transversals with the
required distances. Any obstruction to two colours contradicts minimality. -/
theorem exists_packing (h : Hyp G) :
    ∃ B : Finset V, Packed G B ∧ TwoColor G (Finset.univ \ B) := by
  classical
  let choices := Finset.univ.filter (fun B : Finset V => Packed G B ∧ Hits G B)
  let cores := fun B : Finset V => Finset.univ.filter (Core G B)
  have nonempty : choices.Nonempty := by
    obtain ⟨B, hp, hb⟩ := transversal h
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hb⟩⟩
  obtain ⟨B, hB, hmin⟩ := choices.exists_min_image (fun B => (cores B).card) nonempty
  obtain ⟨_, hp, hb⟩ := Finset.mem_filter.mp hB
  refine ⟨B, hp, ?_⟩
  by_contra bad
  obtain ⟨C, hc, odd⟩ := odd_core h hb bad
  obtain ⟨A, ha, ht, hnot, sub⟩ := hc.improve h hb hp odd
  have lt : cores A ⊂ cores B := by
    refine Finset.ssubset_def.mpr ⟨?_, ?_⟩
    · intro D hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub D (Finset.mem_filter.mp hd).2⟩
    · intro rev
      exact hnot (Finset.mem_filter.mp (rev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))).2
  exact (Finset.card_lt_card lt).not_ge
    (hmin A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, ht⟩))

end Packing
