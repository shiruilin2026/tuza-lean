import Tuza.Draft21Regular
import Tuza.Draft14Family

/-! §§21–22. The two-singleton sites register only individual uses.
The list of tickets is determined before the priority draw. On every
draw we charge the regular orders and all remaining ticket fees, and
identify the contacts still needing an external payment. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {T : Edges V} {e f r : Sym2 V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
  {K : C.BlockKit} {X : C.RegularIndex} {B : Finset (Fin (singleCount F))}

namespace DraftFamily
variable (A : X.DraftFamily K B) {i j : B}


def tickets (i : Fin (singleCount F)) : C.TicketSite (X.entry i) :=
  if hi : i ∈ B then (A.row ⟨i,hi⟩).ticket else TicketSite.nil C (X.entry_single i)

theorem tickets_at (i : B) : A.tickets i = (A.row i).ticket := by
  simp [tickets,i.property]

theorem flat : X.Flat B A.tickets := by
  intro i hi
  rw [show A.tickets i = (A.row ⟨i,hi⟩).ticket from A.tickets_at ⟨i,hi⟩]
  exact (A.row ⟨i,hi⟩).roles.safe

theorem tickets_total : (∑ i ∈ B, ((A.tickets i).fee : ℝ)) = A.Fee := by
  rw [← sum_coe_sort B (fun i => ((A.tickets i).fee : ℝ)),Fee,Rat.cast_sum]
  exact sum_congr rfl fun i _ => by rw [A.tickets_at i]

theorem claim {b : Bool} {c : V → Bool} {a : A.Slots}
    (he : T = (A.note a).contact) (hr : (A.note a).required b c) :
    X.claimList B A.tickets b c T := by
  refine .inr ⟨a.1,a.1.property,?_⟩
  rw [A.tickets_at a.1]
  exact ⟨a.2,he,hr⟩

namespace Permissions
variable {A} (P : A.Permissions) (L : X.Plans)
include h hi

theorem fixedBills (ho : B ⊆ X.outsideSites) :
    ∃ (Q : X.Orders) (Y : Draft14.Coin V → C.MarkBuy) (u : Draft14.Coin V → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 21 (3 * B.card)) ∧
      (𝔼 s, C.tallyWeight (u s)) + X.totalOrders L Q +
        (∑ i ∈ B, ((A.tickets i).fee : ℝ)) ≤ 86 * B.card ∧
      (∀ i : B, ∀ b σ c s T e k, C.Incidence (X.entry i) T e k →
        (¬C.Dispensable (X.entry i) T ∨ k ∉ extended G F) →
        ¬ K.secured b σ c T → Disjoint T (Y s b σ c) →
        X.claimList B A.tickets b c T ∨ (X.ToRegular i T ∧ X.fulfills i T Q b) ∨
        (b = true ∧ A.Boundary i T ∧ ¬P.gate i T true s ∧ ¬X.ToRegular i T)) := by
  obtain ⟨D,hd⟩ := TicketSheet.make h.feasible A.note (A.note_inj h)
  have H : A.Registered D := by
    refine ⟨fun a => ⟨a,by rw [hd]⟩,?_⟩
    intro i j hj
    rw [hd] at hj
    exact ((A.simple j).1 hj).elim
  obtain ⟨Q,Y,u,hs,hp,hq⟩ := P.regular h hi L ho H D.plain
  refine ⟨Q,Y,u,hs.localCount,?_,?_⟩
  · rw [A.tickets_total]
    exact (le_add_of_nonneg_right (sum_nonneg fun i _ =>
      Rat.cast_nonneg.mpr (P.route_credit h hi ho i))).trans hp
  intro i b σ c s T e k I hD hn hm
  rcases hs.protected_hits i b σ c s T e k I hD hn with hhit|⟨a,he,hr⟩|⟨rfl,hb,hg⟩
  · cases b
    · exact (hhit hm).elim
    obtain ⟨x,hx,hy,_⟩ := hhit
    exact (disjoint_left.mp hm hx hy).elim
  · rw [hd] at he hr
    exact .inl (A.claim he hr)
  by_cases ht : X.ToRegular i T
  · exact .inr (.inl ⟨ht,hq i T hb.1⟩)
  exact .inr (.inr ⟨rfl,hb,by simpa [route,ht] using hg,ht⟩)

theorem bills (ho : B ⊆ X.outsideSites) :
    ∃ N : ∀ i, C.TicketSite (X.entry i), X.Flat B N ∧
    ∃ (Q : X.Orders) (Y : Draft14.Coin V → C.MarkBuy) (u : Draft14.Coin V → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 21 (3 * B.card)) ∧
      (𝔼 s, C.tallyWeight (u s)) + X.totalOrders L Q +
        (∑ i ∈ B, ((N i).fee : ℝ)) ≤ 86 * B.card ∧
      (∀ i : B, ∀ b σ c s T e k, C.Incidence (X.entry i) T e k →
        (¬C.Dispensable (X.entry i) T ∨ k ∉ extended G F) →
        ¬ K.secured b σ c T → Disjoint T (Y s b σ c) →
        X.claimList B N b c T ∨ (X.ToRegular i T ∧ X.fulfills i T Q b) ∨
        (b = true ∧ A.Boundary i T ∧ ¬P.gate i T true s ∧ ¬X.ToRegular i T)) :=
  ⟨A.tickets,A.flat,P.fixedBills h hi L ho⟩

end Permissions

include h hi in
/-- One common register still works if the offered fractions depend
on the priority and page choices. The contact draw is averaged last. -/
theorem averageBills {Ω : Type*} [Fintype Ω] [Nonempty Ω] (L : X.Plans)
    (P : Ω → A.Permissions) (ho : B ⊆ X.outsideSites) :
    ∃ N : ∀ i, C.TicketSite (X.entry i), X.Flat B N ∧
    ∃ (Q : Ω → X.Orders) (Y : Ω → Draft14.Coin V → C.MarkBuy)
      (u : Ω → Draft14.Coin V → C.MarkTally),
      (∀ w s, C.MarkBound (Y w s) (u w s) 21 (3 * B.card)) ∧
      (𝔼 w, 𝔼 s, (C.tallyWeight (u w s) + X.totalOrders L (Q w))) +
        (∑ i ∈ B, ((N i).fee : ℝ)) ≤ 86 * B.card ∧
      (∀ w, ∀ i : B, ∀ b σ c s T e k, C.Incidence (X.entry i) T e k →
        (¬C.Dispensable (X.entry i) T ∨ k ∉ extended G F) →
        ¬ K.secured b σ c T → Disjoint T (Y w s b σ c) →
        X.claimList B N b c T ∨ (X.ToRegular i T ∧ X.fulfills i T (Q w) b) ∨
        (b = true ∧ A.Boundary i T ∧ ¬(P w).gate i T true s ∧ ¬X.ToRegular i T)) := by
  choose Q Y u hl hp hc using fun w => (P w).fixedBills h hi L ho
  refine ⟨A.tickets,A.flat,Q,Y,u,hl,?_,hc⟩
  have hh := expect_le_expect (s := univ) fun w _ => hp w
  simp only [expect_add_distrib,Fintype.expect_const] at hh ⊢
  exact hh

/-- An incidence of an open triangle has an exterior key, including
when the incidence at this end is dispensable. -/
theorem outer_key {m : Fin (singleCount F)} (I : C.Incidence (X.entry m) T e r)
    (ht : OpenTriad G F T) : r ∉ extended G F := by
  obtain ⟨_,_,_,he,p,hp,t,_,H,rfl⟩ := I
  obtain ⟨a,ha,hn⟩ := ht
  rw [mem_insert,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · exact (hn (mem_union_left _ (in_old_support (mem_sdiff.mp he).1))).elim
  · exact (hn (mem_union_left _ (in_old_support (mem_sdiff.mp hp).1))).elim
  rwa [← C.tag_exterior hn H]

end DraftFamily
end
end Tuza.ColorPlan.RegularIndex
