import Tuza.UnsharedFund
import Tuza.PairTotal

/-! # Paying a shared set of blue edges once across all singles -/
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


def blueBooks (C : ColorPlan G F) := occupied (books (F \ C.B)) ∩ C.blue

def bookOnly (E : Edges V) (i : Fin (singleCount F)) :=
  ∃ f ∈ X.entry i, ∀ T e k, C.Incidence (X.entry i) T e k →
    e = f ∨ ∃ a ∈ E, a ∈ T

def bookSites (E : Edges V) := X.claimPending.filter (X.bookOnly E)

def sharedPay (E : Edges V) : C.MarkBuy :=
  MarkBuy.pack (C := C) fun a : E => fun _ _ => longCross a.val

def sharedSponsor (E : Edges V) (j : Fin (singleCount F)) : Contract C :=
  fun i _ _ _ _ T => i = j ∧ ∃ a ∈ E, a ∈ T

def sharedBuyer (E : Edges V) (j i : Fin (singleCount F)) : C.MarkBuy :=
  if i = j then sharedPay E else fun _ _ _ => ∅

def sharedCost (E : Edges V) (j i : Fin (singleCount F)) : ℝ :=
  if i = j then 58 * E.card else 0

variable {E : Edges V}

theorem shared_hits {b : Bool} {σ : C.B → Fin 3} {c : V → Bool}
    (he : E ⊆ C.blue) (ht : ∃ a ∈ E, a ∈ T) (hn : ¬K.secured b σ c T) :
    ¬Disjoint T (sharedPay (C := C) E b σ c) := by
  obtain ⟨a,ha,hat⟩ := ht
  have hc : crossing a c := Bool.eq_false_iff.mpr
    (fun hh => hn ⟨a,hat,.inl ⟨he ha,hh⟩⟩)
  exact not_disjoint_iff.mpr ⟨a,hat,mem_biUnion.mpr ⟨⟨a,ha⟩,mem_univ _,
    by simp [longCross,hc]⟩⟩

include h

theorem shared_bill (he : E ⊆ C.blue) (j i : Fin (singleCount F)) :
    (markBill (C := C) (sharedBuyer E j i) : ℝ) ≤ sharedCost E j i := by
  by_cases hj : i = j
  case neg => simp [sharedBuyer,sharedCost,hj,markBill]
  rw [sharedBuyer,sharedCost,ite_eq_left hj,ite_eq_left hj]
  have ht : markBill (C := C) (sharedPay E) ≤ 58 * E.card := by
    refine (MarkBuy.pack_bound (C := C)
      (fun a : E => fun _ _ => longCross a.val)).trans ?_
    have hh (a : E) : markBill (C := C) (fun _ _ => longCross a.val) = 58 :=
      longCross_bill C (h.feasible.occupied_edges (in_old_support (mem_sdiff.mp (he a.property)).1))
    simp [hh,mul_comm]
  simpa using (Rat.cast_le (K := ℝ)).mpr ht

theorem book_funded (he : E ⊆ C.blue) (hj : j ∈ X.outsiders D) (H : X.bookOnly E i) :
    X.NetClaim K P D L (sharedSponsor E j) i (58 + sharedCost E j i) := by
  obtain ⟨f,hf,hB⟩ := H
  let A : C.MarkBuy := fun b σ c => longCross f c ∪ sharedBuyer E j i b σ c
  apply X.contract_net
  refine ⟨TicketSite.nil C (X.entry_single i),fun _ => X.noRequests,fun _ _ => A,?_,?_,?_⟩
  · have hy := MarkBuy.union_bound (C := C) (fun _ _ => longCross f) (sharedBuyer E j i)
    rw [longCross_bill C (h.feasible.occupied_edges (IsFeasible.single_sub (X.entry_single i) hf))] at hy
    have hh := (Rat.cast_le (K := ℝ)).mpr hy
    rw [Rat.cast_add] at hh
    simp only [ClaimCost,TicketSite.nil_fee,Rat.cast_zero,add_zero,Fintype.expect_const,
      X.no_orders,zero_add]
    simpa [A] using hh.trans (add_le_add le_rfl (shared_bill h he j i))
  · intro w
    constructor
    · intro b σ c s T hm hn hh
      obtain ⟨rfl,ht⟩ := hm
      have h₀ := hh.mono_right subset_union_right
      rw [sharedBuyer,ite_eq_left rfl] at h₀
      exact shared_hits K he ht hn h₀
    intro b σ c s T e k I _ hn hh
    rcases hB _ _ _ I with rfl|ht
    · have hx : crossing e c := (I.unpaid hn).1
      have he : e ∈ T := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := I; simp
      exact False.elim (disjoint_left.mp hh he
        (mem_union_left _ (by simp [longCross,hx])))
    exact .inl ⟨j,hj,rfl,ht⟩
  exact fun j => False.elim (notMem_empty _ j.property)

theorem blue_books_bound (C : ColorPlan G F) :
    (blueBooks C).card ≤ 5 * (books (F \ C.B)).card := by
  have hb : books (F \ C.B) ⊆ F := (filter_subset _ _).trans sdiff_subset
  refine (card_le_card inter_subset_left).trans ?_
  rw [(h.feasible.mono hb).card_occupied (triangles_triple G)]
  have hh : (books (books (F \ C.B))).card ≤ (books (F \ C.B)).card := card_filter_le _ _
  omega

theorem giant_books (H : X.GiantLong i f) : X.bookOnly (blueBooks C) i := by
  obtain ⟨g,m,r,a,u,p,b,d,t,A,J,_,_,hl⟩ := H
  refine ⟨f,A.first,?_⟩
  intro T e k I
  by_cases hef : e = f
  · exact .inl hef
  rcases hl e I.2.2.1 hef _ I.full with rfl|rfl
  · exact .inr ⟨a,mem_inter.mpr ⟨support_subset_occupied A.book A.spoke,
      C.nonbase_blue A.ordinary.nonbase⟩,by simp⟩
  have hh := J.call.blue h.feasible
  obtain ⟨v,hv,hb,_⟩ := J.call
  exact .inr ⟨b,mem_inter.mpr ⟨support_subset_occupied (C.ordinary hv) (fixed_subset _ hb),hh⟩,
    by simp⟩

end
end Tuza.ColorPlan.RegularIndex
