import Tuza.DuoRigidity
import Tuza.DuoContractOffer

/-! Section 21, head payments for basic contacts. Carry the witness
for a standard price through the construction of a local bill. The
witness is needed when both ends of a contact quote a price. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}


/-- An offer below 12 is made only with the different-red witness. -/
def DraftSide (C : ColorPlan G F) (S : Edges V) (e r : Sym2 V) (o : Offer) :=
  o = .relaxed ∨ ¬ C.DuoRigid S e r

structure DraftDuty (C : ColorPlan G F) (S T : Edges V) (o : Offer) : Prop where
  duty : C.DuoDuty S T o
  side : ∃ e ∈ S, ∃ p r, C.Primary e p r ∧ T = {e,p,r} ∧ C.DraftSide S e r o

theorem DraftDuty.meets (A : C.DraftDuty S T o) : ¬Disjoint T S := by
  obtain ⟨e,he,_,_,_,rfl,_⟩ := A.side
  exact not_disjoint_iff.mpr ⟨_,by simp,he⟩

include h in
theorem DraftDuty.witness (A : C.DraftDuty S T o) (J : C.PriorityJoin S R e f r)
    (ht : T = {f,e,r}) (hd : S ≠ R) : C.DraftSide S e r o := by
  obtain ⟨x,hx,p,y,H,rfl,hs⟩ := A.side
  have hm : x ∈ ({f,e,r} : Edges V) := by rw [←ht]; simp
  rw [mem_insert,mem_insert,mem_singleton] at hm
  have he : x = e := by
    rcases hm with rfl|he|rfl
    · exact False.elim (hd (singleton_injective (h.feasible.owner J.left J.right
        (by simpa using hx) (by simpa using J.second))))
    · exact he
    exact False.elim (J.outer (mem_union_left _ (IsFeasible.single_sub J.left hx)))
  have hr : y = r := by
    have hy : y ∈ ({f,e,r} : Edges V) := by rw [←ht]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|h₀
    · exact False.elim (H.outer (mem_union_left _ (IsFeasible.single_sub J.right J.second)))
    · exact False.elim (H.outer (mem_union_left _ (IsFeasible.single_sub J.left J.first)))
    exact h₀
  exact he ▸ hr ▸ hs

include h hi in
theorem DraftDuty.cheap {v : Offer} (A : C.DraftDuty S T o) (B : C.DraftDuty R T v)
    (hs : {S} ∈ F) (hr : {R} ∈ F) (hn : R ≠ S) (ho : o.price < 9) :
    v = .relaxed := by
  obtain ⟨_,_,_,J,ht,HC⟩ := A.duty.contact h hi hs hr hn B.meets
  have hh := (HC.resolve_left (not_le.mpr ho)).2.2
  exact (B.witness h J.flip ht hn).resolve_right (fun he => he hh)

include h hi in
/-- The large and doubled exclusions imply that a pair of quoted
prices always funds the entire heads activation, i.e. 72 quarters. -/
theorem DraftDuty.compatible {v : Offer} (A : C.DraftDuty S T o) (B : C.DraftDuty R T v)
    (hs : {S} ∈ F) (hr : {R} ∈ F) (hn : R ≠ S) : 72 ≤ o.units + v.units := by
  by_cases ho : o.price < 9
  · obtain rfl := A.cheap h hi B hs hr hn ho
    cases o <;> decide
  by_cases hv : v.price < 9
  · obtain rfl := B.cheap h hi A hr hs hn.symm hv
    cases v <;> decide
  have h₁ : 36 ≤ o.units := by unfold Offer.price at ho; exact_mod_cast (show (36:ℚ) ≤ o.units by linarith)
  have h₂ : 36 ≤ v.units := by unfold Offer.price at hv; exact_mod_cast (show (36:ℚ) ≤ v.units by linarith)
  omega

theorem DraftSide.two (hg : g ∈ S) (hne : g ≠ e)
    (A : Two (C.ExteriorOption g)) : C.DraftSide S e r o :=
  .inr fun H => H.no_two hg hne A

theorem DraftSide.option (hg : g ∈ S) (hne : g ≠ e)
    (A : C.ExteriorOption g k) (hk : k ≠ r) : C.DraftSide S e r o :=
  .inr fun H => hk (H.fixed_color hg hne A)

/-- On tails, a discarded dispensable incidence must actually use a mark.
This retains *every* basic contact, even when its own end is dispensable. -/
def BlockKit.DraftHome (K : C.BlockKit) (S : Edges V) (p : ℚ) : Prop :=
  ∃ A : C.TailRule, (∀ c σ T e k, C.Incidence S T e k →
      (¬C.Dispensable S T ∨ k ∉ extended G F) →
      ¬K.secured false σ c T → ¬Disjoint T (A c σ)) ∧
    44 * (𝔼 c, 𝔼 σ, ((A c σ).card : ℚ)) ≤ p

theorem BlockKit.TailCost.draft_home {v : ℚ} (H : K.TailCost S S v) : K.DraftHome S v := by
  obtain ⟨A,ha,hp⟩ := H
  exact ⟨A,fun c σ T e k I _ => ha c σ T e k I.2.2.1 I,hp⟩

namespace BlockKit
variable {O : Bool → Edges V → Prop} {p q z n : ℚ}

def DraftPlan (K : C.BlockKit) (S : Edges V) (O : Bool → Edges V → Prop) (p : ℚ) : Prop :=
  ∃ (R : C.TicketSite S) (A : C.MarkBuy), R.DuoRoles ∧ (∀ σ, Cut.Reads 21 (A true σ)) ∧
    markBill (C := C) A + R.fee + p ≤ 86 ∧
    ∀ b σ c T e k, C.Incidence S T e k → (¬C.Dispensable S T ∨ k ∉ extended G F) → ¬K.secured b σ c T →
      Disjoint T (A b σ c) → R.Due T b c ∨ O b T

theorem DraftPlan.make (H : K.DraftHome S q) (R : C.TicketSite S) (hr : R.DuoRoles)
    (Z : (V → Bool) → Edges V) (hl : Cut.Reads 21 Z)
    (hc : ∀ σ c T e k, C.Incidence S T e k → (¬C.Dispensable S T ∨ k ∉ extended G F) → ¬K.secured true σ c T →
      Disjoint T (Z c) → R.Due T true c ∨ O true T)
    (hp : 72 * (𝔼 c, ((Z c).card : ℚ)) + q + R.fee + p ≤ 86) :
    K.DraftPlan S O p := by
  obtain ⟨A, hA, hq⟩ := H
  refine ⟨R, fun b σ c => if b then Z c else A c σ, hr, fun _ => hl, ?_, ?_⟩
  · simp only [markBill, ↓reduceIte, Bool.false_eq_true, Fintype.expect_const]
    linarith only [hp, hq]
  rintro (_|_) σ c T e k I hd hn hh
  · exact False.elim (hA c σ T e k I hd hn hh)
  exact hc σ c T e k I hd hn hh

theorem DraftPlan.lights (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (H : K.DraftHome S q) (L : C.Lights S U n)
    (Z : (V → Bool) → Edges V) (hl : Cut.Reads 21 Z)
    (hz : 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ z)
    (hc : ∀ σ c T e k, C.Incidence S T e k → (¬C.Dispensable S T ∨ k ∉ extended G F) → ¬K.secured true σ c T →
      Disjoint T (Z c) → T ∈ U ∨ O true T)
    (hp : z + q + n * (27/4) + p ≤ 86) : K.DraftPlan S O p := by
  obtain ⟨R, _, hr, hq, hd⟩ := TicketSite.light_receipt hf hs L.1
  exact DraftPlan.make H R hr Z hl (fun σ c T e k I hD hn hh =>
    (hc σ c T e k I hD hn hh).imp_left (fun ht => hd K σ c T ht hn))
    (by linarith only [hq, hp, hz, L.2])

theorem DraftPlan.scaled {E : Selects V} {d : ℕ}
    (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F) (H : K.LocalScaled S E q d)
    (hl : d ≤ 21) (L : C.Lights S U n)
    (hu : ∀ T e k, C.Incidence S T e k → E e k T → T ∈ U) (hp : q + n * (27/4) ≤ 86) :
    K.DraftPlan S (fun _ _ => False) 0 := by
  obtain ⟨A, hw, hh, hA⟩ := H
  obtain ⟨R, _, hr, hq, hd⟩ := TicketSite.light_receipt hf hs L.1
  refine ⟨R, fun b σ c => A b c σ, hr, fun σ => (hw σ).mono hl, ?_, ?_⟩
  · unfold markBill
    linarith only [hA, hq, hp, L.2]
  intro b σ c T e k I _ hn hD
  obtain ⟨rfl, he⟩ := (hh b c σ T e k I hn).resolve_left (fun h => h hD)
  exact .inl (hd K σ c T (hu T e k I he) hn)



theorem DraftPlan.duo (H : K.DraftPlan S O p) : K.DuoPlan S O p := by
  obtain ⟨R,A,hR,hA,hp,hc⟩ := H
  exact ⟨R,A,hR,hA,hp,fun b σ c T e k I hd => hc b σ c T e k I (.inl hd)⟩

end BlockKit

inductive BlockKit.DraftOutcome (K : C.BlockKit) (S : Edges V) : Prop where
  | stop (H : K.DraftPlan S (fun _ _ => False) 0)
  | one {T : Edges V} {o : Offer} (A : C.DraftDuty S T o)
      (H : K.DraftPlan S (halfRequest T) o.price)
  | two {T R : Edges V} {o : Offer} (A : C.DraftDuty S T o) (B : C.DraftDuty S R o)
      (H : K.DraftPlan S (bothRequests T R) (2 * o.price))

end
end Tuza.ColorPlan
