import Tuza.CriticalCore
import Tuza.CriticalPacking

/-! # Deletion of one triangle in a minimal obstruction

The loss of one packing unit and three covering units is forced.
Keeping a minimum cover of the remaining graph fixed, each edge of
the deleted triangle has its own witness.
-/
namespace Tuza.Critical49
open Finset Components FullCut
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {T D : Edges V} {e : Sym2 V} (h : Critical49 G)

include h

theorem residue : 20 * coveringNumber G ≤ 49 * packingNumber G + 11 := by
  have hj : triangles G ∈ parts (triangles G) := by rw [h.single_component]; simp
  obtain ⟨T,ht⟩ := (decomposition (triangles G)).nonempty _ hj
  have hp : IsPacking (triangles G) {T} := by simp [IsPacking,ht]
  have his : ∀ U ∈ triangles G, Disjoint U T → ∀ W ∈ ({T} : PageGroup (Sym2 V)),
      Disjoint W U := by
    intro U _ hd W hw
    obtain rfl := mem_singleton.mp hw
    exact hd.symm
  obtain ⟨H,hs,hp',hc⟩ := strip_packing hp his
  rw [card_singleton] at hp'
  rw [triangles_triple G T ht] at hc
  have := h.smaller H hs hp'
  omega

theorem residue_mod : 9 ≤ (49 * packingNumber G) % 20 := by
  have := h.exact_cover
  have := h.residue
  omega

omit h in
private theorem lift_cover (hD : IsCover (triangles (G.deleteEdges T)) D) :
    IsCover (triangles G) (D ∪ T) := by
  intro U hU
  by_cases hd : Disjoint U T
  · obtain ⟨a,ha,ha'⟩ := hD U (triangle_deleteEdges_iff.mpr ⟨hU,hd⟩)
    exact ⟨a,ha,mem_union_left _ ha'⟩
  obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp hd
  exact ⟨a,ha,mem_union_right _ ha'⟩

theorem delete_triangle (ht : T ∈ triangles G) :
    coveringNumber (G.deleteEdges T) + 3 = coveringNumber G ∧
      packingNumber (G.deleteEdges T) + 1 = packingNumber G := by
  let H := G.deleteEdges T
  have hs : triangles H ⊆ triangles G := fun _ hU => (triangle_deleteEdges_iff.mp hU).1
  have hp : packingNumber H + 1 ≤ packingNumber G := by
    obtain ⟨P,hP,hc⟩ := exists_packing (triangles H)
    have hP' : IsPacking (triangles G) P := ⟨hP.1.trans hs,hP.2⟩
    have hd (U) (hu : U ∈ P) : Disjoint T U :=
      (triangle_deleteEdges_iff.mp (hP.1 hu)).2.symm
    have hn : T ∉ P := by
      intro hm
      obtain ⟨a,ha⟩ := (triangles_triple G).ne ht
      exact disjoint_left.mp (hd _ hm) ha ha
    have hh := (hP'.insert ht hd).card_le
    rw [card_insert_of_notMem hn,hc] at hh
    exact hh
  have hc : coveringNumber G ≤ coveringNumber H + 3 := by
    obtain ⟨C,hC,hsize⟩ := (triangles_triple H).exists_cover
    have hh := (lift_cover (T:=T) (G:=G) hC).tau_le.trans (card_union_le _ _)
    rw [hsize,triangles_triple G T ht] at hh
    exact hh
  have hh := h.smaller H hs hp
  have hb := h.bad
  change coveringNumber H + 3 = coveringNumber G ∧ packingNumber H + 1 = packingNumber G
  omega

/-- A minimum residual cover extends to a minimum cover containing all of T. -/
theorem residual_minimum (ht : T ∈ triangles G) (hD : IsCover (triangles (G.deleteEdges T)) D)
    (hc : D.card = coveringNumber (G.deleteEdges T)) :
    IsCover (triangles G) (D ∪ T) ∧ (D ∪ T).card = coveringNumber G ∧ Disjoint D T := by
  have hh : coveringNumber G ≤ (D ∪ T).card := (lift_cover hD).tau_le
  have he : D.card + T.card = coveringNumber G := by
    rw [hc,triangles_triple G T ht,(h.delete_triangle ht).1]
  have hu := card_union_add_card_inter D T
  exact ⟨lift_cover hD,by omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩

theorem residual_witness (ht : T ∈ triangles G) (hD : IsCover (triangles (G.deleteEdges T)) D)
    (hc : D.card = coveringNumber (G.deleteEdges T)) (he : e ∈ T) :
    ∃ U ∈ triangles G, e ∈ U ∧ Disjoint U D ∧ Disjoint U (T.erase e) := by
  have hn : ¬IsCover (triangles G) (D ∪ T.erase e) := by
    intro H
    have hh : coveringNumber G ≤ D.card + (T.erase e).card :=
      H.tau_le.trans (card_union_le _ _)
    rw [hc,card_erase_of_mem he,triangles_triple G T ht] at hh
    have := (h.delete_triangle ht).1
    omega
  unfold IsCover at hn
  push Not at hn
  obtain ⟨U,hu,hU⟩ := hn
  obtain ⟨a,ha,ha'⟩ := lift_cover hD U hu
  have haT := (mem_union.mp ha').resolve_left (fun hm => hU a ha (mem_union_left _ hm))
  have hae : a = e := by
    by_contra hne
    exact hU a ha (mem_union_right _ (mem_erase.mpr ⟨hne,haT⟩))
  have hd : Disjoint U (D ∪ T.erase e) := disjoint_left.mpr (fun b hb => hU b hb)
  exact ⟨U,hu,hae ▸ ha,disjoint_union_right.mp hd⟩

end Tuza.Critical49
