import Tuza.DoubleLists

/-! # Lemma 5.1 and the repair bound on the double-list domain -/
namespace Tuza
open Finset Sym2 Components
namespace ColorPlan
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E S : Finset (Sym2 V)}
    {a b c x y z : V} {e f g k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

include h hinj in
theorem OmittedSet.by_frames (L : C.OmittedSet E)
    (one : ∀ S, {S} ∈ F → (S ∩ E).card ≤ 1)
    (three : ∀ {a b c x y z}, C.ThreeFrame E a b c x y z → False)
    (two : ∀ {a b c x y}, C.PairFrame E a b c x y → False) :
    C.MultipleExclusions E := by
  constructor
  · intro e he f hf g hg ht
    obtain ⟨a,b,c,rfl,rfl,rfl,heq⟩ := named_contact ht rfl
    obtain ⟨_,_,_,M⟩ := L.three_frame h hinj one (heq ▸ ht) he hf hg
    exact three M
  · intro e he f hf g hg ht
    obtain ⟨a,b,c,rfl,rfl,rfl,heq⟩ := named_contact ht rfl
    obtain ⟨_,_,M⟩ := L.pair_frame h.feasible one (heq ▸ ht) he hf hg
    exact two M

namespace DoubleLists
variable (L : C.DoubleLists E)
include L h hinj

theorem no_cross (M : C.PairFrame E a b c x y) : C.NoCross b c x y := by
  have ho := L.omitted h hinj
  intro r hr he k hk
  rw [mem_insert,mem_singleton] at hr
  rcases hr with rfl | rfl
  · have ht : tri a c x ∈ triangles G := triangle_mem G
      (triangle_subset_edges G M.abc (tip_edge _ _ _)) he
      (show G.Adj a x from triangle_subset_edges G
        ((h.feasible.valid _ M.abx).subset (mem_singleton_self _)) (tip_edge _ _ _)).symm
    rw [book_sides] at ht
    have hb := ho.single_partner_key h hinj M.ac M.abx (tip_edge _ _ _) ht hk
    exact (L.unused_edge h hinj M.ac).2 ⟨k,hb.any⟩
  · have ht : tri a b y ∈ triangles G := triangle_mem G
      (triangle_subset_edges G M.abc (by simp [tri] : s(a,b) ∈ _)) he
      (show G.Adj a y from triangle_subset_edges G
        ((h.feasible.valid _ M.acy).subset (mem_singleton_self _)) (tip_edge _ _ _)).symm
    rw [book_sides] at ht
    have hb := ho.single_partner_key h hinj M.ab M.acy (tip_edge _ _ _) ht hk
    exact (L.unused_edge h hinj M.ab).2 ⟨k,hb.any⟩

theorem multiple : C.MultipleExclusions E := by
  refine (L.omitted h hinj).by_frames h hinj (L.one h hinj) ?_ ?_
  · intro a b c x y z M
    obtain ⟨p,q⟩ := L.tips h M.abx M.ab
    obtain ⟨r,s⟩ := L.tips h M.bcz M.bc
    obtain ⟨u,t⟩ := L.tips h M.acy M.ac
    exact M.no_three_two h p q r s t u
  · intro a b c x y M
    obtain ⟨p,q⟩ := L.tips h M.abx M.ab
    obtain ⟨r,s⟩ := L.tips h M.acy M.ac
    exact M.no_pair_two h (L.no_cross h hinj M) q p r s

/-- The only possible uncovered triangles are ordinary choices or
use the closing of a single ordinary book. -/
theorem exposed {T} (ht : T ∈ triangles G) (hm : ¬ Disjoint T (core F))
    (hd : Disjoint T (core F \ E)) :
    ∃ a b u, T = tri a b u ∧ s(a,b) ∈ E ∧
      ((∃ i ∈ books (F \ C.B), s(a,b) ∈ closings G i) ∨
        ∃ i j, C.OrdinaryChoice a b u i j) :=
  (L.omitted h hinj).exposed h hinj (L.multiple h hinj) ht hm hd

end DoubleLists
end ColorPlan

theorem NormalBlocks.double_saving {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {B O : GroupFamily (Sym2 V)} {C : ColorPlan G (B ∪ O)}
    {E Q : Finset (Sym2 V)} (N : NormalBlocks G O B) (hi : C.DistinctInputs)
    (L : C.DoubleLists E) (hp : C.PaysChoices E Q) :
    5 * coveringNumber G + 7 * deficit (triangles G) + (supplement G (B ∪ O)).card +
      E.card ≤ 13 * packingNumber G + Q.card :=
  N.repairs_thirteen ((L.omitted N.optimal hi).repair N.optimal hi
    (L.multiple N.optimal hi) hp)

end Tuza
