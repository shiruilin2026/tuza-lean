import Tuza.Opposite
import Tuza.SingleMark

/-! # Staging the compatible-choice exchange (Lemma 6.2)

Insert the two choices and the shared contact as three singles first.
The new singles can themselves serve as partners. Thus a witness using
a spoke of its choice needs no separate accounting case.
-/
namespace Tuza
open Finset Sym2

section General
variable {E : Type*} [DecidableEq E] {H P : Finset (Finset E)}
  {F D : GroupFamily E} {X : Finset E}

/-- An intermediate family after deleting D, freeing X and inserting
a packing. It has no new book base and costs at most one point under
the indicated budget. -/
theorem IsFeasible.stage_choices (h : IsFeasible H F) (h3 : TripleSystem H)
    (hd : D ⊆ F) (hp : IsPacking H P) (hav : Avoidable F X)
    (hfree : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D ∨ e ∈ X)
    (hbudget : score D + X.card ≤ 3 * P.card + 1) :
    ∃ A, IsFeasible H A ∧ score F ≤ score A + 1 ∧ bases A ⊆ bases F ∧
      occupied A ⊆ occupied (F \ D) ∪ P.biUnion id := by
  have hav' : Avoidable (F \ D) X := fun g hg => hav g (mem_sdiff.mp hg).1
  obtain ⟨B,hb,ho,hbs,hcost,_⟩ := (h.mono sdiff_subset).trim_avoiding h3 hav'
  have hsep : Disjoint (occupied (allSingles P)) (occupied B) := by
    rw [occupied_allSingles]
    refine disjoint_left.mpr fun e he heB => ?_
    obtain ⟨her,hn⟩ := mem_sdiff.mp (ho heB)
    exact (hfree e he (occupied_mono sdiff_subset her)).elim
      (fun hm => disjoint_left.mp (h.disjoint_parts hd) hm her) hn
  refine ⟨_,hp.feasible.union hb hsep,?_,?_,?_⟩
  · have hle : (X ∩ occupied (F \ D)).card ≤ X.card := card_le_card inter_subset_left
    have hold := score_union (show Disjoint D (F \ D) from disjoint_sdiff)
    rw [union_sdiff_of_subset hd] at hold
    rw [score_union (hp.feasible.disjoint_of_occupied h3 hsep),score_allSingles]
    omega
  · intro e he
    obtain ⟨g,hg,heg⟩ := mem_biUnion.mp he
    obtain ⟨hg,hgc⟩ := mem_filter.mp hg
    rcases mem_union.mp hg with hg|hg
    · obtain ⟨u,_,rfl⟩ := mem_image.mp hg
      simp at hgc
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp (hbs (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hgc⟩,heg⟩))
    obtain ⟨hi,hic⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hic⟩,hei⟩
  · rw [occupied_union,occupied_allSingles,union_comm]
    exact union_subset_union (Subset.trans ho sdiff_subset) (Subset.refl _)

end General

namespace ColorPlan

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R U : Finset (Sym2 V)} {m n a b r k e : Sym2 V}

/-- Local information at a regular single in §6.1. The two witnesses
on each demand may be basic, full contacts or reserves. -/
structure Regular (C : ColorPlan G F) (S : Finset (Sym2 V)) (m : Sym2 V)
    (R : Finset (Sym2 V)) : Prop where
  single : {S} ∈ F
  unused : m ∈ S
  clear : ∀ l, ¬ C.LooseKey m l
  lists : ∀ e ∈ S, e ≠ m → Two (C.LooseKey e)
  choice : ∃ x y d i j, m = s(x,y) ∧ R = tri x y d ∧ C.OrdinaryChoice x y d i j

/-- Each choice uses two spokes of different books. Compatibility
requires distinct spokes and one page avoiding all requests per book. -/
def Compatible (C : ColorPlan G F) (m n : Sym2 V) (R U : Finset (Sym2 V)) : Prop :=
  Disjoint (R.erase m) (U.erase n) ∧ Avoidable (F \ C.B) (R.erase m ∪ U.erase n)

namespace Regular
variable (L : C.Regular S m R)
include L

theorem triangle : R ∈ triangles G := by
  obtain ⟨_,_,_,_,_,_,rfl,hc⟩ := L.choice
  exact hc.triangle

theorem chosen : m ∈ R := by
  obtain ⟨_,_,_,_,_,rfl,rfl,_⟩ := L.choice
  simp [tri]

theorem spoke (he : e ∈ R.erase m) : C.OrdinarySpoke e := by
  obtain ⟨x,y,d,i,j,rfl,rfl,hc⟩ := L.choice
  obtain ⟨hn,he⟩ := mem_erase.mp he
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  rcases he.resolve_left hn with rfl|rfl
  · exact ⟨_,hc.left,hc.first,hc.first_spoke⟩
  · exact ⟨_,hc.right,hc.second,hc.second_spoke⟩

theorem occupied (he : e ∈ R) : e ∈ occupied (F \ C.B) := by
  by_cases hn : e = m
  · exact hn.symm ▸ IsFeasible.single_sub (C.single_ordinary L.single) L.unused
  exact (mem_sdiff.mp (L.spoke (mem_erase.mpr ⟨hn,he⟩)).nonbase).1

theorem only_single (he : e ∈ R) (hc : e ∈ core (F \ C.B)) : e = m := by
  by_contra hn
  obtain ⟨_,_,_,hnot⟩ := L.spoke (mem_erase.mpr ⟨hn,he⟩)
  exact hnot hc

theorem count : (R.erase m).card = 2 := by
  rw [card_erase_of_mem L.chosen,triangles_triple _ _ L.triangle]

end Regular

/-- A putative common contact, allowing all tagged edges. -/
structure GuardPair (C : ColorPlan G F) (S T : Finset (Sym2 V)) (m n : Sym2 V)
    (R U : Finset (Sym2 V)) (a b r k : Sym2 V) : Prop where
  left : C.Regular S m R
  right : C.Regular T n U
  sep : S ≠ T
  compat : C.Compatible m n R U
  first : a ∈ S
  second : b ∈ T
  triad : {a,b,r} ∈ triangles G
  tag : C.Tag r k

namespace GuardPair
variable (J : C.GuardPair S T m n R U a b r k)
include J

theorem flip : C.GuardPair T S n m U R b a r k :=
  ⟨J.right,J.left,J.sep.symm,⟨J.compat.1.symm,by rw [union_comm]; exact J.compat.2⟩,
    J.second,J.first,by rw [insert_comm]; exact J.triad,J.tag⟩

theorem separate (h : IsFeasible (triangles G) F) : Disjoint S T := by
  simpa using (show Disjoint (support {S}) (support {T}) from
    h.disjoint J.left.single J.right.single (by simpa using J.sep))

theorem demand (h : IsFeasible (triangles G) F) : a ≠ m := by
  intro heq
  apply J.left.clear k
  rw [← heq]
  exact ⟨b,C.single_nonbase h J.right.single J.second,r,J.tag,J.triad⟩

theorem other (h : IsFeasible (triangles G) F) : ∃ e ∈ S, e ≠ a ∧ e ≠ m := by
  have hsub : ({a,m} : Finset _) ⊆ S := insert_subset J.first (singleton_subset_iff.mpr J.left.unused)
  have hc : (S \ {a,m}).card = 1 := by
    rw [card_sdiff_of_subset hsub,card_pair (J.demand h),
      triangles_triple _ _ ((h.valid _ J.left.single).subset (mem_singleton_self _))]
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (S \ {a,m}).card by omega)
  simpa using (show ∃ e ∈ S, e ≠ a ∧ e ≠ m from ⟨e,(mem_sdiff.mp he).1,by
    simpa using (mem_sdiff.mp he).2⟩)

theorem cross_free (h : IsFeasible (triangles G) F)
    (he : e ∈ S) : e ∉ U := by
  intro heu
  have hcore : e ∈ core (F \ C.B) :=
    mem_biUnion.mpr ⟨_,C.single_ordinary J.left.single,by simpa using he⟩
  have heq := J.right.only_single heu hcore
  exact disjoint_left.mp (J.separate h) he (heq.symm ▸ J.right.unused)

theorem clear_contact (h : IsFeasible (triangles G) F) :
    Disjoint R ({a,b,r} : Finset _) := by
  refine disjoint_right.mpr fun e he heR => ?_
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact J.demand h (J.left.only_single heR
      (mem_biUnion.mpr ⟨_,C.single_ordinary J.left.single,by simpa using J.first⟩))
  · exact J.flip.cross_free h J.second heR
  · exact C.tag_out h J.tag (J.left.occupied heR)

theorem separated_choices (h : IsFeasible (triangles G) F) : Disjoint R U := by
  refine disjoint_left.mpr fun e heR heU => ?_
  have hn : e ≠ m := fun he => J.cross_free h (he.symm ▸ J.left.unused) heU
  have hn' : e ≠ n := fun he => J.flip.cross_free h (he.symm ▸ J.right.unused) heR
  exact disjoint_left.mp J.compat.1 (mem_erase.mpr ⟨hn,heR⟩) (mem_erase.mpr ⟨hn',heU⟩)

theorem avoid (h : IsFeasible (triangles G) H) (hsub : F \ C.B ⊆ H) :
    Avoidable H (R.erase m ∪ U.erase n) := by
  intro g hg
  by_cases hm : g ∈ F \ C.B
  · exact J.compat.2 g hm
  obtain ⟨u,hu⟩ := (h.valid _ hg).nonempty
  refine ⟨u,hu,disjoint_left.mpr fun e he heu => ?_⟩
  have ho : e ∈ occupied (F \ C.B) :=
    (mem_union.mp he).elim (fun hx => J.left.occupied (mem_erase.mp hx).2)
      (fun hx => J.right.occupied (mem_erase.mp hx).2)
  obtain ⟨i,hi,hei⟩ := mem_biUnion.mp ho
  exact hm ((h.owner (hsub hi) hg hei (subset_support hu heu)) ▸ hi)

end GuardPair
end ColorPlan
end Tuza
