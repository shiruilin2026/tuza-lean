import Tuza.UnsharedBlocker

/-! # Off-slot unpaid opponents with a short ordinary spoke -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

open Credits (halfPow bit)
variable {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}
    {R : Finset (Edges V)} (Q : X.Orders)

def NotShortBook (j : Fin (singleCount F)) :=
  ¬ ∃ f g m a r u, C.KMember (X.entry j) f g m a r u

include h

theorem blocked_giant (hn : ¬ X.AddedReceiver j l k)
    (B : C.Giant (X.entry j) l g m a r j') :
    r = k ∧ C.MarkedAdditions (X.entry j) l := by
  have H : ¬ (r = k → ¬ C.MarkedAdditions (X.entry j) l) := by
    intro hd
    apply hn
    refine ⟨_,_,_,_,B.short_spoke h.feasible,ShortSpoke.of_giant_endpoint B hd,?_⟩
    intro ho
    obtain ⟨hl,hm,_⟩ := B.distinct h.feasible
    rcases B.added with ⟨s,hs⟩|hs
    · obtain ⟨_,_,_,U,_⟩ := hs.as_side B.second hl.symm
      exact notMem_empty _ ((ho.2 _ B.second hl.symm) ▸ U.member)
    obtain ⟨_,_,_,U,_⟩ := hs.as_side B.last hm.symm
    exact notMem_empty _ ((ho.2 _ B.last hm.symm) ▸ U.member)
  push Not at H
  exact H

theorem blocked_spoke (J : C.PriorityJoin (X.entry i) (X.entry j) f l k)
    (hn : ¬ X.AddedReceiver j l k) (hK : X.NotShortBook j)
    (B : C.ThirdGrowth (X.entry j) e g m r) (H : C.Primary g a r) (ha : C.OrdinarySpoke a) :
    e = l ∧ r = k ∧ C.MarkedAdditions (X.entry j) e ∧ C.fullTriangles m = ∅ ∧
      2 ≤ (C.baseTriangles g).card := by
  have h₀ : C.BasicKey l k := ⟨J.outer,f,C.single_nonbase h.feasible J.left J.first,J.flip.contact⟩
  have hel : l = e := by
    rcases B.location h J.second with hh|rfl|rfl
    · exact hh
    · obtain rfl := B.unique k h₀
      obtain rfl := partner_of_same_red J.flip.contact H.triangle
      exact False.elim (ha.off_single J.left J.first)
    exact False.elim (B.empty _ h₀)
  subst l
  have hs : X.entry j = {e,g,m} :=
    Subset.antisymm (fun _ hu => by
      rw [mem_insert,mem_insert,mem_singleton]
      exact B.location h hu) (insert_subset B.first (insert_subset B.second
        (singleton_subset_iff.mpr B.last)))
  have hm : C.basicTriangles m = ∅ := by
    apply eq_empty_of_forall_notMem
    intro T ht
    obtain ⟨ht,u,hu,s,hout,rfl⟩ := C.mem_basicTriangles.mp ht
    exact B.empty _ ⟨hout,_,hu,ht⟩
  obtain ⟨v,hv,hb,hx⟩ := ha
  have W : C.ShortSpoke (X.entry j) e g a r v :=
    ⟨B.single,B.first,B.second,B.fg,hv,hb,hx,H.outer,H.triangle,B.unique⟩
  have R {y q d s} (U : C.SideBase (X.entry j) e y q d s) (ho : s ∉ extended G F) :
      False := by
    have hm' := (X.blocked_giant h hn
      (W.added_giant h hs hm U.edge U.other ⟨_,U.member⟩)).2 U
    obtain ⟨u,hu,hm⟩ := C.inBlock s hm'
    exact ho (zone_sub_extended (mem_filter.mp (C.sub hu)).1
      (show s ∈ C.zone u from by rw [zone,ite_eq_left hu];exact hm))
  have he : C.fullTriangles m = ∅ := by
    apply eq_empty_of_forall_notMem
    intro T ht
    obtain ⟨_,_,_,U,ho,_⟩ := B.from_third h ht
    exact R U ho
  have hc : 2 ≤ (C.baseTriangles g).card := by
    by_contra! hc
    obtain ⟨_,_,_,_,_,U,ho,_⟩ := B.spoke_outside h he (by omega) H ⟨_,hv,hb,hx⟩ hK
    exact R U ho
  obtain ⟨hr,hM⟩ := X.blocked_giant h hn (W.added_giant h hs hm B.second B.fg.symm
    (card_pos.mp (by omega)))
  exact ⟨rfl,hr,hM,he,hc⟩

theorem third_opponent (J : C.PriorityJoin (X.entry i) (X.entry j) f l k)
    (hn : ¬ X.AddedReceiver j l k) (hK : X.NotShortBook j)
    (B : C.ThirdGrowth (X.entry j) e g m r)
    (hc : (C.fullTriangles m).Nonempty ∨ (C.baseTriangles g).card ≤ 1) :
    ∀ a, C.Primary g a r → SinglePartner F (X.entry j) {g,a,r} := by
  intro a H
  rcases H.other h B.single B.second with ha|ha
  · obtain ⟨_,_,_,he,hp⟩ := X.blocked_spoke h J hn hK B H ha
    exact False.elim (hc.elim (fun hh => nonempty_iff_ne_empty.mp hh he) (fun hh => by omega))
  exact ha

end
end Tuza.ColorPlan.RegularIndex
