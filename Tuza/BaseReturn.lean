import Tuza.PackBase
import Tuza.AllChords

/-! # Paying for one base witness out of six -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Finset (Sym2 V)}
    {U : PageGroup (Sym2 V)} {a b u : V} {e f d r : Sym2 V}

theorem BaseOpening.trade {Q} (R : BaseOpening G H U T e d)
    (h : IsOptimal (triangles G) H) (L : DeletedSingles D H) (hc : D.card = 3)
    (ht : S ∈ triangles G) (hs : S ⊆ occupied D) (he : e ∈ occupied D)
    (hn : e ∉ S) (hw : Prepared G H D {S,T} Q 5)
    (hrep : d ∈ Q.biUnion id → d ∈ occupied (H \ D)) : False := by
  have hd : Disjoint S T := disjoint_left.mpr fun _ hx ht' =>
    hn ((R.only h.feasible L (hs hx) ht') ▸ hx)
  have hp : IsPacking (triangles G) {S,T} :=
    ((empty_packing _).insert R.triangle (by simp)).insert ht (by simpa using hd)
  have hne : S ≠ T := by
    obtain ⟨u,hu⟩ := (triangles_triple G).ne ht
    exact fun hst => disjoint_left.mp hd hu (hst ▸ hu)
  refine h.six_base_batch L.1 L.2 hc R.book (L.not_book R.book) R.closing R.off
    ?_ hrep hp (card_pair hne) hw.pack hw.size hw.clear ?_ hw.paid
  · simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union]
    intro hm
    exact R.away (hm.resolve_left fun hx => R.off (L.core_mem (hs hx)))
  · intro q hq hqo
    simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union] at hq
    rcases hq with hq|hq
    · exact .inl (hs hq)
    rcases R.old _ hq hqo with hh|hh
    · exact .inl (hh.symm ▸ he)
    · exact .inr hh

namespace ThreeFrame
variable {E : Finset (Sym2 V)} {c x y z : V}
    (M : C.ThreeFrame E a b c x y z)

include M in
theorem deleted_singles (hsub : F \ C.B ⊆ H) : DeletedSingles (tripleD a b c x y z) H :=
  ⟨M.deleted.trans hsub,by simp [tripleD]⟩

omit [Fintype V] in
theorem central_in : tri a b c ⊆ occupied (tripleD a b c x y z) := by
  rw [occupied_eq]
  intro q hq
  simp only [book_sides,mem_insert,mem_singleton,mem_union] at hq ⊢
  grind only

end ThreeFrame
end Tuza.ColorPlan
