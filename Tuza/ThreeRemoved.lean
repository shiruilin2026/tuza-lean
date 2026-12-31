import Tuza.Prepared
import Tuza.TerminalTips
import Tuza.ManyPartners

/-! # Removing the three singles of a terminal triangle (§5) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)

abbrev tripleD (a b c x y z : V) : GroupFamily (Sym2 V) :=
  {{tri a b x},{tri a c y},{tri b c z}}

abbrev sixPoints (a b c x y z : V) : Finset V := {a,b,c,x,y,z}

namespace ThreeFrame
include M in
theorem deleted : tripleD a b c x y z ⊆ F \ C.B :=
  insert_subset (C.single_ordinary M.abx) (insert_subset (C.single_ordinary M.acy)
    (singleton_subset_iff.mpr (C.single_ordinary M.bcz)))

include M in
theorem group_count : (tripleD a b c x y z).card = 3 := by
  have hd := M.nodup
  simp at hd
  have h₁ : tri a b x ≠ tri a c y := by
    intro he
    have hm : s(a,b) ∈ tri a c y := by rw [← he]; simp [tri]
    simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff] at hm
    grind only
  have h₂ : tri a b x ≠ tri b c z := by
    intro he
    have hm : s(a,b) ∈ tri b c z := by rw [← he]; simp [tri]
    simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff] at hm
    grind only
  have h₃ : tri a c y ≠ tri b c z := by
    intro he
    have hm : s(a,c) ∈ tri b c z := by rw [← he]; simp [tri]
    simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff] at hm
    grind only
  simp [tripleD,h₁,h₂,h₃]

include M in
theorem points : score (tripleD a b c x y z) = 9 := by
  have hb : books (tripleD a b c x y z) = ∅ := by
    apply filter_eq_empty_iff.mpr
    simp [tripleD]
  rw [score,hb,M.group_count]
  rfl

omit [Fintype V] in
theorem inside : Within (tripleD a b c x y z) (sixPoints a b c x y z) := by
  refine Within.add (Within.add (Within.one ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_ <;> simp [sixPoints]

omit [Fintype V] in
theorem occupied_eq :
    occupied (tripleD a b c x y z) = tri a b x ∪ tri a c y ∪ tri b c z := by
  simp [tripleD,occupied,union_assoc,support_singleton]

include M in
theorem impossible {Q} (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hp : Prepared G H (tripleD a b c x y z) {tri a b c} Q 6) : False := by
  have hpack : IsPacking (triangles G) {tri a b c} := (empty_packing _).insert M.abc (by simp)
  refine ho.many_partners (triangles_triple G) (M.deleted.trans hsub) hpack hp.pack hp.clear
    ?_ hp.paid ?_ ?_
  · intro e he _
    rw [occupied_eq]
    simp only [singleton_biUnion,id_eq,book_sides,mem_insert,mem_singleton,mem_union] at he ⊢
    grind only
  · rw [M.points,hp.size,card_singleton]
  · exact .inl (by rw [M.group_count,card_singleton]; decide)

end ThreeFrame
end Tuza.ColorPlan
