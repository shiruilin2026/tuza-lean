import Tuza.AllChords
import Tuza.PairExchange
import Tuza.OmissionCover

/-! # Simultaneous omissions when both demands have two basic options

Only local list sizes on singles are assumed. In particular no
sparsity hypothesis on the omitted set is used.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E S : Finset (Sym2 V)}
    {a b c x y z : V} {e f g k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

def DoubleLists (C : ColorPlan G F) (E : Finset (Sym2 V)) : Prop :=
  ∀ g ∈ E, ∃ S : Finset (Sym2 V), {S} ∈ F ∧ g ∈ S ∧
    ∀ e ∈ S, e ≠ g → Two (C.BasicKey e)

namespace DoubleLists
variable (L : C.DoubleLists E)
include L h

theorem at_single (hs : {S} ∈ F) (hg : g ∈ E) (hm : g ∈ S) :
    ∀ e ∈ S, e ≠ g → Two (C.BasicKey e) := by
  obtain ⟨T,ht,hg',he⟩ := L g hg
  have heq : S = T := singleton_injective (h.feasible.owner hs ht
    (show g ∈ _ by simpa using hm) (by simpa using hg'))
  exact heq.symm ▸ he

theorem tips (hs : {tri a b x} ∈ F) (hg : s(a,b) ∈ E) :
    Two (C.HasBasicTip a x) ∧ Two (C.HasBasicTip b x) := by
  have hh := L.at_single h hs hg (by simp [tri])
  have hd := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have hm : s(b,x) ∈ tri a b x := by simp [tri]
  refine ⟨(hh _ (tip_edge _ _ _) ?_).basic_tips hs (tip_edge _ _ _),
    (hh _ hm ?_).basic_tips hs hm⟩ <;> simp only [ne_eq,Sym2.eq_iff] <;> grind only

include hinj

theorem unused_edge (hg : g ∈ E) : C.Eligible g ∧ ¬∃ k, C.AnyKey g k := by
  obtain ⟨S,hs,hm,_⟩ := L g hg
  induction g using Sym2.ind with | h a b =>
  obtain ⟨u,v,w,_,_,_,rfl⟩ := (mem_triangles G).mp ((h.feasible.valid _ hs).subset
    (mem_singleton_self _))
  obtain ⟨x,he⟩ := page_form hm
  rw [he] at hs hm
  obtain ⟨hp,hq⟩ := L.tips h hs hg
  have hd := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have hx := tip_edge a b x
  have hy : s(b,x) ∈ tri a b x := by simp [tri]
  have hxy : s(a,x) ≠ s(b,x) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  have ha : s(a,x) ≠ s(a,b) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  have hb : s(b,x) ≠ s(a,b) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  obtain ⟨p,q,hp',hq',hne⟩ := hq.basic_keys
  have hl : C.UnusedLists s(a,x) s(b,x) s(a,b) :=
    .inl ⟨hp.basic_keys,p,q,hp'.plain,hq'.plain,hne⟩
  exact ⟨⟨_,hs,hm,_,hx,_,hy,hxy,ha,hb,.inl hl⟩,
    C.unused h hinj hs hx hy hm hxy ha hb hl⟩

theorem omitted : C.OmittedSet E :=
  ⟨fun _ hg => (L.unused_edge h hinj hg).1,
    fun _ hg _ hb => False.elim ((L.unused_edge h hinj hg).2 ⟨_,hb.any⟩),
    fun _ hg _ _ _ hb _ => False.elim ((L.unused_edge h hinj hg).2 ⟨_,hb.any⟩)⟩

theorem one (S) (hs : {S} ∈ F) : (S ∩ E).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨hem,heE⟩ := mem_inter.mp he
  obtain ⟨hfm,hfE⟩ := mem_inter.mp hf
  by_contra hne
  obtain ⟨k,_,hk,_,_⟩ := L.at_single h hs hfE hfm e hem hne
  exact (L.unused_edge h hinj heE).2 ⟨k,hk.any⟩

end DoubleLists
end Tuza.ColorPlan
