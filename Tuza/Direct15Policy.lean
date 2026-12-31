import Tuza.Direct15U
import Tuza.Direct20Bids

/-! # Section 15. The K, Y and scarce endpoints opposite U and U₂
Except at the issued all-marked adjacency the only possible uncovered
scarce contact lies at a shared B and loses a priority comparison. -/
namespace Tuza.ColorPlan.RegularIndex.Direct15
open Finset Sym2 FullCut Tuza.Requests Tuza.Tickets
open Tuza.Credits (bit)
open Tuza.Credits.Priority
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {i : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (prepaid : Finset (Edges V))
    (X : C.RegularIndex) (P : X.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z)
    (A : C.Giant S f e m a r i) (U : C.SideBase S f p q d l) (hl : l ∉ extended G F)


section Geometry
variable (J : C.PriorityJoin S T f g t) (hu : r = t → ¬ C.MarkedAdditions S f)
include h hi A J hu

theorem indispensable : ¬ C.Dispensable T {g,f,t} := by
  intro hd
  rw [insert_comm] at hd
  have W := J.common h.feasible
  have hm : ∀ b ∈ S, b ≠ f → b ≠ e → C.basicTriangles b = ∅ := by
    intro b hb hbf hbe
    rw [A.face,mem_insert,mem_insert,mem_singleton] at hb
    obtain rfl := (hb.resolve_left hbf).resolve_left hbe
    apply eq_empty_of_forall_notMem
    intro R hr
    obtain ⟨hx,q,hq,s,hs,rfl⟩ := C.mem_basicTriangles.mp hr
    exact A.empty _ ⟨hs,q,hq,hx⟩
  have ht := (A.short_spoke h.feasible).guard_red W h hi J.outer hd hm
  obtain ⟨_,_,_,_,B,ho⟩ := side_of_not_marked (hu ht.symm)
  exact A.guard_addition h hi W J.outer hd B.edge B.other (B.exterior ho)

theorem shared_B (H : C.OptionSide T g k) :
    ¬ Three (C.ExteriorOption k) ∧ C.ExteriorOption k t := by
  by_cases hr : r = t
  · subst r
    obtain ⟨_,_,_,_,B,ho⟩ := side_of_not_marked (hu rfl)
    obtain ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
    obtain ⟨hn,_,he⟩ := J.issued_bc h hi A hn B ho H
    exact ⟨hn,he⟩
  have J' := J.flip
  obtain ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,hn⟩ := J'.shape h.feasible
  obtain ⟨hn,_,he,_⟩ := J'.mixed h hi H A hn hr
  exact ⟨hn,he⟩

theorem scarce_case {rate : ScarceRate} (G' : C.Scarce T g k n)
    (hr : C.PriceRow T g k n rate) (hn : rate ≠ .direct) (hs : rate ≠ .split) :
    rate = .B ∧ C.ExteriorOption k t ∧ C.PriorityBC T g := by
  have step (hc : 2 ≤ (C.exteriorOptions k).card) :
      (C.exteriorOptions k).card = 2 ∧ C.ExteriorOption k t ∧ C.PriorityBC T g := by
    have H : C.OptionSide T g k := ⟨G'.blank,G'.second,G'.fg.symm,by
      simpa only [Two,one_lt_card_iff,mem_exteriorOptions] using
        (show 1 < (C.exteriorOptions k).card from hc)⟩
    obtain ⟨h₃,he⟩ := shared_B h hi A J hu H
    exact ⟨(card_exteriorOptions G'.single G'.second).trans (H.card_two G'.single h₃),
      he,G'.blank,_,G'.second,G'.fg.symm,H.two⟩
  cases hr with
  | direct => contradiction
  | split => contradiction
  | B hc _ => exact ⟨rfl,(step hc.ge).2⟩
  | C3 hc _ => have := (step (by omega)).1; omega
  | C4 hc _ => have := (step (by omega)).1; omega
  | L _ _ _ H =>
    obtain ⟨he,hm⟩ := J.flip.L_giant h hi A H
    exact (hu he hm).elim
  | P _ _ _ H _ _ =>
    obtain ⟨he,hm⟩ := J.flip.P_giant h hi A H
    exact (hu he hm).elim

end Geometry

open Draft14.Direct20
variable {o : Fin (singleCount F)} (D' : Draft14.Direct20.Policy X) {w' : JointDraw V}

include h hi in
theorem missed_main (A : C.Giant (X.entry o) f e m a r i)
    (J : C.PriorityJoin (X.entry o) T f g t) (hu : r = t → ¬ C.MarkedAdditions (X.entry o) f)
    (hp : D'.L.ask D'.M ∅ (X.entry o) f ⊆ D'.pre)
    (ho : o ∈ X.outsideSites) (hout : X.entry o ∉ X.shortMembers)
    (hm : D'.refers P w' o {f,g,t}) :
    T ∈ C.scarceSites ∧ C.PriorityBC T g ∧ ¬key w'.1 f < key w'.1 g := by
  rw [insert_comm] at hm
  rcases (D'.same h J.flip hm).2 with ⟨hy,he,_⟩|⟨z,he,hh,_,hn⟩|⟨hk,_⟩
  · exact (J.giant_no_Y h hi A (he.symm ▸ D'.fan _ hy)).elim
  · subst T g
    have hr : D'.Y.rate z ≠ .direct := by
      intro he
      rw [Draft14.Direct20.Policy.duty,ScarceTable.obligation,he,ScarceRate.demand] at hn
      exact hn trivial
    have hs : D'.Y.rate z ≠ .split := by
      intro he
      rw [Draft14.Direct20.Policy.duty,ScarceTable.obligation,he,ScarceRate.demand] at hn
      exact hn (.inl (indispensable h hi A J hu))
    obtain ⟨hb,hb',hbc⟩ := scarce_case h hi A J hu (D'.Y.face z) (D'.Y.row z) hr hs
    exact ⟨z.property,hbc,D'.B_order h hb J.flip hb' ho hout hm⟩
  exact (D'.K_paid h J.flip hk hp hm).elim

include h hi in
/-- At U, no uncovered long contact can also have been delegated from
the K, Y or scarce account, once the named K recipients have been paid. -/
theorem opposeU (H : X.GiantLong o f)
    (ho : o ∈ X.outsideSites) (hout : X.entry o ∉ X.shortMembers)
    (hp : D'.L.ask D'.M ∅ (X.entry o) f ⊆ D'.pre)
    {j' : Fin (singleCount F)} (B : Opposite D'.L D'.M X o j' f g t w'.1) :
    ¬ D'.refers P w' o {f,g,t} := by
  intro hm
  obtain ⟨e,m,r,a,i,p,q,d,l,A,U,hl,_⟩ := H
  have hu : r = t → ¬C.MarkedAdditions (X.entry o) f := by
    intro _ hmark
    obtain ⟨i,hi,hm⟩ := C.inBlock l (hmark U)
    exact hl (zone_sub_extended (mem_filter.mp (C.sub hi)).1
      (show l ∈ C.zone i from by rw [zone,ite_eq_left hi];exact hm))
  obtain ⟨hs,hbc,hn⟩ := missed_main h hi X P D' A B.join hu hp ho hout hm
  exact hn (B.prior (fun he => (mem_sdiff.mp (D'.L.ask_sub D'.M ∅ he)).2 hs)
    (.inr (.inl hbc)))
end
end Tuza.ColorPlan.RegularIndex.Direct15
