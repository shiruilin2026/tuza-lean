import Tuza.ThirdTicket

/-! # Reserving the third addition's bit in the reciprocal ticket (§17)

The base is xw. The two reciprocal users have third vertices v,z and
the unconditional light user's third vertex is y. The extra prescription
on u makes the third addition inactive, leaving the two short purchases.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Tickets
open Tuza.Credits (PricedBase)
noncomputable section

namespace ThirdSpoke
variable (A : C.ThirdSpoke u v x z d) (J : C.SideBase (tri u v x) s(u,v) s(v,x) s(x,w) l s(v,w))
    {D : Tickets.Tests V} (L : C.TicketGroup D {v,z} ∅ {y})
    (hb : D.b = x) (hx : D.x = w)
include A J h L hb hx

theorem reserve :
    D.b ∉ ({u} : Finset V) ∧ D.x ∉ ({u} : Finset V) ∧
    Disjoint (({v,z} : Finset V) ∪ {y}) {u} := by
  have hn := tri_distinct ((h.feasible.valid _ A.lengths.single).subset (mem_singleton_self _))
  have huz := (show C.TicketBase u z from ⟨_,A.third.call⟩).adj h.feasible
  have hwu : w ≠ u := by
    rintro rfl
    exact (show C.TicketBase x w from ⟨_,J.call⟩).no_single h.feasible
      ⟨_,A.lengths.single,by rw [eq_swap]; exact A.third.edge⟩
  have huy : u ≠ y := by
    rintro rfl
    have U := (L.light u (mem_singleton_self _)).use
    unfold UseOn at U
    rw [hb,hx] at U
    exact A.light_fresh h J (by split at U; exact .inr U; exact .inl U)
  simp [hb,hx,hn.2.2,hwu,hn.1,huz.ne,huy]

theorem reciprocal_price :
    (9/4 : ℚ) ≤ 72 * mass (D.bonus ({v,z} ∪ {y}) {u} (fun _ => true)) ∧
    PricedBase ((D.weight {v,z} ∅ {y} ∅ -
      72 * mass (D.bonus ({v,z} ∪ {y}) {u} (fun _ => true)) : ℚ) : ℝ)
      (Credits.C 2 0 1) := by
  obtain ⟨hu,hv,hd⟩ := A.reserve h J L hb hx
  have hh := card_pair (A.spoke.adj h.feasible).ne
  have hc := L.bonus_price h hh rfl (card_singleton _) (fun _ => true) hu hv (by simp) hd
  rw [hh,card_empty,card_singleton] at hc
  refine ⟨?_,hc⟩
  have hb' : D.b ∉ ({v,z} : Finset V) ∪ {y} := by
    intro he
    rcases mem_union.mp he with he|he
    · exact (L.probe _ (mem_union_left _ he)).use.away h.feasible |>.1 rfl
    exact (L.light _ he).use.away h.feasible |>.1 rfl
  have hx' : D.x ∉ ({v,z} : Finset V) ∪ {y} := by
    intro he
    rcases mem_union.mp he with he|he
    · exact (L.probe _ (mem_union_left _ he)).use.away h.feasible |>.2 rfl
    exact (L.light _ he).use.away h.feasible |>.2 rfl
  have hg := D.bonus_mass (fun _ => true) hb' hx' hu hv hd
    ((card_union_le _ _).trans (by rw [hh,card_singleton])) (by simp)
  have hn : Credits.halfPow 5 = 1/32 := by decide +kernel
  linarith only [hg,hn]

omit A J in
theorem reciprocal_event (hv : D.side v = false) (hz : D.tip v = z)
    {c : V → Bool} (hc : D.bonus ({v,z} ∪ {y}) {u} (fun _ => true) c) :
    ¬ Simultaneous c s(u,x) s(u,z) ∧
    shortSpoke s(v,x) s(v,z) s(u,x) s(u,z) s(x,w) s(x,z) c = {s(v,x)} ∧
    s(x,w) ∈ D.buy ({v,z} ∪ ∅) (∅ ∪ {y}) c ∧
    Simultaneous c s(v,x) s(v,z) ∧ Simultaneous c s(w,z) s(v,z) := by
  have hn : ¬ Simultaneous c s(u,x) s(u,z) := by
    have ht := hc.2 u (mem_singleton_self _)
    simp only [spin,hb] at ht
    exact fun hm => Bool.false_ne_true (hm.1.symm.trans (by simpa using ht))
  have hi : v ∈ ({v,z} : Finset V) := mem_insert_self _ _
  have hj : z ∈ ({v,z} : Finset V) := by simp
  obtain ⟨hp,_,_,hA,hB⟩ := L.simultaneous h hi hj hz (singleton_nonempty _) hc
  have hw := (L.probe _ (mem_union_left _ hi)).partner h
    (L.probe z (mem_union_left _ hj)).use hz
  have hz' : D.side z = true := by simp [hw.1,hv]
  have hJ := (activation D v c).mp ⟨hc.1.1,hc.1.2 v (mem_union_left _ hi)⟩
  simp only [demandAt,hv,hz',Bool.false_eq_true,↓reduceIte,hb,hx,
    eq_swap (a := x) (b := v),eq_swap (a := z) (b := v)] at hA hB hJ
  rw [hb,hx] at hp
  refine ⟨hn,?_,hp,hA,hB⟩
  simp [shortSpoke,Tuza.Requests.act,hA,hn,hJ]

end ThirdSpoke
end
end Tuza.ColorPlan
