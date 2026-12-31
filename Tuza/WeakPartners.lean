import Tuza.WeakPairs
import Tuza.BasicPage

/-! # The single partner required for a designation at O or M (§14) -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

def HasSingleContact (C : ColorPlan G F) (S : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  ∃ T ∈ C.basicTriangles e, SinglePartner F S T

include h
theorem spoke_or_partner (hs : {S} ∈ F) (he : e ∈ S) (ht : T ∈ C.basicTriangles e) :
    C.BasicSpoke e T ∨ SinglePartner F S T := by
  obtain ⟨ht,f,hf,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨i,hi,hei⟩ := mem_biUnion.mp (mem_sdiff.mp hf).1
  have hiF := (mem_sdiff.mp hi).1
  rcases h.feasible.valid _ hiF with ⟨U,_,rfl⟩|⟨U,_,W,_,hn,_,rfl⟩
  · rw [support_singleton] at hei
    exact .inr ⟨U,hiF,fun hS => C.tagged_partner_out h.feasible hs he ht
      (a := r) (.inl ⟨hr,rfl⟩) (hS ▸ hei),not_disjoint_iff.mpr ⟨f,by simp,hei⟩⟩
  have hiB : ({U,W} : PageGroup _) ∈ books (F \ C.B) := mem_filter.mpr ⟨hi,card_pair hn⟩
  refine .inl ⟨ht,f,r,⟨_,hiB,hei,?_⟩,hr,rfl⟩
  intro hm
  obtain ⟨j,hj,hej⟩ := mem_biUnion.mp hm
  obtain rfl := h.feasible.owner (mem_sdiff.mp hj).1 hiF (fixed_subset _ hej) hei
  exact (mem_sdiff.mp hf).2 (mem_biUnion.mpr ⟨_,hiB,hej⟩)

theorem long_designation (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S)
    (hl : 2 ≤ C.basicSize e) (hshort : C.basicSize f = 1) (hb : C.BasicSpoke f T) :
    C.HasSingleContact S e := by
  obtain ⟨p,r,P,A,_⟩ := ShortSpoke.of_lengths hs he hf hl hshort hb
  by_contra hn
  have hsub : C.basicTriangles e ⊆ C.obligations e r := by
    intro t ht
    exact mem_obligations.mpr (.inl ((spoke_or_partner h hs he ht).resolve_right
      fun hu => hn ⟨_,ht,hu⟩))
  exact (by decide : ¬(2 ≤ (1:ℕ))) (hl.trans ((card_le_card hsub).trans (A.basic_page h)))

namespace ThreeLists
variable (D : C.ThreeLists S e f g k l)
include D
theorem designation : C.HasSingleContact S f ∨ C.HasSingleContact S e := by
  by_cases hs : C.HasSingleContact S f
  · exact .inl hs
  obtain ⟨w,hw,ht⟩ := D.left.2
  have hb : {f,w,k} ∈ C.basicTriangles f :=
    C.mem_basicTriangles.mpr ⟨ht,w,hw,k,D.left.1,rfl⟩
  have hsp := (spoke_or_partner h D.single D.first hb).resolve_right (fun hh => hs ⟨_,hb,hh⟩)
  exact .inr (long_designation h D.single D.long D.first
    ((C.two_basic_iff D.single D.long).mp D.wide) (D.short_one h) hsp)

omit D in
set_option maxHeartbeats 650000 in
theorem fixed_pair (A : C.ThreeLists (tri a x y) s(x,y) s(a,x) s(a,y) k k) :
    ∃ u, k = s(a,u) ∧ C.basicTips a x = {u} ∧ C.basicTips a y = {u} := by
  obtain ⟨t,W⟩ := A.left.tip
  obtain ⟨q,Z⟩ := A.right.tip
  obtain ⟨b,_,hb⟩ := W.2.2
  obtain ⟨c,_,hc⟩ := Z.2.2
  obtain ⟨ht,ht'⟩ := W.openTip.ends hb
  obtain ⟨hq,hq'⟩ := Z.openTip.ends hc
  have heq : t = q := C.tagged_tip_unique h.feasible A.single A.first A.second
    (hb ▸ W.1) (hc ▸ Z.1) (k := k) (.inl ⟨W.2.1,rfl⟩) ht ht' hq hq'
  subst q
  have hk := (W.fan Z h A.single).1
  refine ⟨t,hk,?_,?_⟩
  · symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr (C.mem_basicTips.mpr ⟨_,W⟩)
    rw [C.card_basicTips,A.short_one h,card_singleton]
  symm
  apply eq_of_subset_of_card_le
  · exact singleton_subset_iff.mpr (C.mem_basicTips.mpr ⟨_,Z⟩)
  rw [C.card_basicTips,A.flip.short_one h,card_singleton]

omit D in
theorem weak_long (W : C.Weak (tri a x y))
    (A : C.ThreeLists (tri a x y) s(x,y) s(a,x) s(a,y) k l) :
    C.basicSize s(x,y) = 2 := by
  by_cases hh : k = l
  case neg => exact A.long_two h hh
  subst l
  obtain ⟨u,_,hx,hy⟩ := A.fixed_pair h
  have hl := (C.two_basic_iff A.single A.long).mp A.wide
  change (C.basicTriangles s(x,y)).card = 2
  by_contra! hn
  exact W.2.2 _ _ ⟨W.1,a,x,y,u,rfl,rfl,rfl,⟨hx,hy,by omega⟩⟩

end ThreeLists
end
end Tuza.ColorPlan
