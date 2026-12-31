import Tuza.StripCore

/-! # Deletions in a counterexample of minimum packing number

After deleting any two edges, even coincident ones, the packing number
is unchanged. In particular one may prescribe a triangle and the edge
along which to exchange it in a maximum packing. -/
namespace Tuza
open Finset FullCut Components
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {T U : Edges V} {e : Sym2 V}
  (h : 49 * packingNumber G < 20 * coveringNumber G)
  (hmin : ∀ H : SimpleGraph V, triangles H ⊆ triangles G →
    packingNumber H < packingNumber G → 20 * coveringNumber H ≤ 49 * packingNumber H)

include h hmin

theorem critical_pair_reduced : PairReduced G := by
  rintro ⟨T,f,d,ht,his⟩
  obtain ⟨H,hsub,hp,hc⟩ := strip_pair ht his
  have := hmin H hsub (by omega)
  omega

/-- Deleting a set of edges either preserves the packing number or
costs strictly fewer than twenty packing units per forty-nine edges. -/
theorem critical_avoid_set (D : Edges V) :
    ∃ P, IsPacking (triangles G) P ∧
      (P.card = packingNumber G ∨ 49 * packingNumber G < 49 * P.card + 20 * D.card) ∧
      ∀ U ∈ P, Disjoint U D := by
  let R := (triangles G).filter fun U => Disjoint U D
  let H := graphOf R
  have hle : H ≤ G := by
    apply (SimpleGraph.fromEdgeSet_le _).mpr
    intro e he
    obtain ⟨U,hu,heu⟩ := mem_biUnion.mp he.1
    exact triangle_subset_edges G (mem_filter.mp hu).1 heu
  have hsub : triangles H ⊆ triangles G := by
    intro U hu
    obtain ⟨a,b,c,hab,hbc,hca,rfl⟩ := (mem_triangles H).mp hu
    exact triangle_mem G (hle hab) (hle hbc) (hle hca)
  obtain ⟨P,hp,heq⟩ := exists_packing (triangles H)
  change P.card = packingNumber H at heq
  have hp' : IsPacking (triangles G) P := ⟨hp.1.trans hsub,hp.2⟩
  refine ⟨P,hp',?_,?_⟩
  · have hpmax : P.card ≤ packingNumber G := hp'.card_le
    rcases hpmax.eq_or_lt with he|hlt
    · exact .inl he
    right
    have hbound := hmin H hsub (by omega)
    obtain ⟨C,hc,hsize⟩ := (triangles_triple H).exists_cover
    have hC : IsCover (triangles G) (C ∪ D) := by
      intro U hu
      by_cases hd : Disjoint U D
      case neg =>
        obtain ⟨e,he,hed⟩ := not_disjoint_iff.mp hd
        exact ⟨e,he,mem_union_right _ hed⟩
      have hR : U ∈ R := mem_filter.mpr ⟨hu,hd⟩
      have hU : U ∈ triangles H := by
        obtain ⟨a,b,c,hab,hbc,hca,rfl⟩ := (mem_triangles G).mp hu
        apply triangle_mem
        · exact (SimpleGraph.fromEdgeSet_adj _).mpr ⟨subset_support hR (by simp [tri]),hab.ne⟩
        · exact (SimpleGraph.fromEdgeSet_adj _).mpr ⟨subset_support hR (by simp [tri]),hbc.ne⟩
        · exact (SimpleGraph.fromEdgeSet_adj _).mpr ⟨subset_support hR (by simp [tri]),hca.ne⟩
      obtain ⟨e,he,hec⟩ := hc _ hU
      exact ⟨e,he,mem_union_left _ hec⟩
    have hub : coveringNumber G ≤ coveringNumber H + D.card :=
      hC.tau_le.trans ((card_union_le _ _).trans (Nat.add_le_add hsize.le le_rfl))
    omega
  intro U hu
  refine disjoint_left.mpr ?_
  intro e he hed
  have hmem := triangle_subset_edges H (hp.1 hu) he
  rw [show H = graphOf R from rfl,graphOf,SimpleGraph.edgeSet_fromEdgeSet] at hmem
  obtain ⟨W,hw,hew⟩ := mem_biUnion.mp (show e ∈ support R from hmem.1)
  exact disjoint_left.mp (mem_filter.mp hw).2 hew hed

theorem critical_avoid_pair (f d : Sym2 V) :
    ∃ P, IsPacking (triangles G) P ∧ P.card = packingNumber G ∧
      ∀ U ∈ P, f ∉ U ∧ d ∉ U := by
  obtain ⟨P,hp,hcard,havoid⟩ := critical_avoid_set h hmin {f,d}
  have hsize : (Finset.card {f,d}) ≤ 2 := card_le_two
  have hpmax : P.card ≤ packingNumber G := hp.card_le
  exact ⟨P,hp,by omega,fun U hu =>
    ⟨fun hf => disjoint_left.mp (havoid U hu) hf (by simp),
      fun hd => disjoint_left.mp (havoid U hu) hd (by simp)⟩⟩

/-- Each edge of each triangle admits a second page which can replace it
in a maximum packing while leaving every other triangle fixed. -/
theorem critical_switch (ht : T ∈ triangles G) (he : e ∈ T) :
    ∃ U ∈ triangles G, U ≠ T ∧ e ∈ U ∧
    ∃ P, IsPacking (triangles G) P ∧ P.card + 1 = packingNumber G ∧
      ∀ W ∈ P, Disjoint T W ∧ Disjoint U W := by
  have hc : (T.erase e).card = 2 := by rw [card_erase_of_mem he,triangles_triple G _ ht]
  obtain ⟨f,d,_,hfd⟩ := card_eq_two.mp hc
  have hT : T = insert e {f,d} := by rw [← hfd,insert_erase he]
  obtain ⟨P,hp,hcard,havoid⟩ := critical_avoid_pair h hmin f d
  have hmeet (W) (hw : W ∈ P) (a) (hat : a ∈ T) (haw : a ∈ W) : a = e := by
    rw [hT,mem_insert,mem_insert,mem_singleton] at hat
    rcases hat with hh|rfl|rfl
    · exact hh
    · exact ((havoid W hw).1 haw).elim
    exact ((havoid W hw).2 haw).elim
  obtain ⟨a,ha,hpa⟩ := hp.covers_of_max hcard (triangles_triple G) T ht
  obtain ⟨U,hu,hau⟩ := mem_biUnion.mp hpa
  obtain rfl := hmeet U hu a ha hau
  have hut : U ≠ T := fun h => (havoid U hu).1 (by rw [h,hT]; simp)
  refine ⟨U,hp.1 hu,hut,hau,P.erase U,hp.restrictTo (erase_subset _ _),?_,?_⟩
  · rw [card_erase_add_one hu,hcard]
  intro W hw
  obtain ⟨hne,hwp⟩ := mem_erase.mp hw
  have hd : Disjoint U W := hp.2 hu hwp hne.symm
  refine ⟨disjoint_left.mpr ?_,hd⟩
  intro f hft hfw
  obtain rfl := hmeet W hwp f hft hfw
  exact disjoint_left.mp hd hau hfw

theorem critical_contains (ht : T ∈ triangles G) :
    ∃ P, IsPacking (triangles G) P ∧ P.card = packingNumber G ∧ T ∈ P := by
  obtain ⟨e,he⟩ := (triangles_triple G).ne ht
  obtain ⟨_,_,_,_,P,hp,hc,hd⟩ := critical_switch h hmin ht he
  have hn : T ∉ P := fun hh => disjoint_left.mp (hd T hh).1 he he
  exact ⟨insert T P,hp.insert ht (fun _ hw => (hd _ hw).1),
    by rw [card_insert_of_notMem hn,hc],mem_insert_self _ _⟩

/-- The same deletion argument prescribes a small packing and forbids a
set of additional edges. Each prescribed triangle uses three deletions
and returns one packing unit. -/
theorem critical_extend_avoiding {P : PageGroup (Sym2 V)} (hp : IsPacking (triangles G) P)
    {D : Edges V} (hd : Disjoint (support P) D) (hk : 11 * P.card + 20 * D.card ≤ 49) :
    ∃ Q, IsPacking (triangles G) Q ∧ Q.card = packingNumber G ∧ P ⊆ Q ∧
      Disjoint (support Q) D := by
  obtain ⟨R,hr,hc,havoid⟩ := critical_avoid_set h hmin (support P ∪ D)
  have hrd : Disjoint (support R) (support P ∪ D) := by
    exact (disjoint_biUnion_left _ _ _).mpr havoid
  obtain ⟨hrp,hrD⟩ := disjoint_union_right.mp hrd
  obtain ⟨hq,hsize⟩ := hp.paste hr (triangles_triple G) hrp.symm
  refine ⟨P ∪ R,hq,?_,subset_union_left,?_⟩
  · have hcard : (support P ∪ D).card = 3 * P.card + D.card := by
      rw [card_union_of_disjoint hd,show (support P).card = _ from hp.card_union (triangles_triple G)]
    have hmax : (P ∪ R).card ≤ packingNumber G := hq.card_le
    omega
  unfold support
  rw [union_biUnion]
  exact disjoint_union_left.mpr ⟨hd,hrD⟩

/-- Every packing of at most four triangles extends to a maximum packing. -/
theorem critical_extend_four {P : PageGroup (Sym2 V)} (hp : IsPacking (triangles G) P)
    (hk : P.card ≤ 4) :
    ∃ Q, IsPacking (triangles G) Q ∧ Q.card = packingNumber G ∧ P ⊆ Q := by
  obtain ⟨Q,hq,hc,hs,_⟩ := critical_extend_avoiding h hmin hp (D := ∅)
    (by simp) (by rw [card_empty]; omega)
  exact ⟨Q,hq,hc,hs⟩

/-- For one or two prescribed triangles, one extra edge can still be forbidden. -/
theorem critical_extend_two {P : PageGroup (Sym2 V)} (hp : IsPacking (triangles G) P)
    (hk : P.card ≤ 2) (he : e ∉ support P) :
    ∃ Q, IsPacking (triangles G) Q ∧ Q.card = packingNumber G ∧ P ⊆ Q ∧ e ∉ support Q := by
  obtain ⟨Q,hq,hc,hs,hd⟩ := critical_extend_avoiding h hmin hp (D := {e})
    (disjoint_singleton_right.mpr he) (by rw [card_singleton]; omega)
  exact ⟨Q,hq,hc,hs,disjoint_singleton_right.mp hd⟩

end
end Tuza
