import Tuza.RepeatedFans

/-! # Partitioning fans by their paired red edge -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g r k : Sym2 V} {a x y u : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}

namespace FanWitness
variable (D : C.FanWitness S f r) {q : Sym2 V}
include D

theorem long_length : 3 ≤ (C.basicTriangles f).card := by
  obtain ⟨_,_,_,_,_,_,rfl,_,L⟩ := D
  exact L.long

theorem short_exists : ∃ g ∈ S, g ≠ f := by
  obtain ⟨_,a,x,y,u,rfl,rfl,_,L⟩ := D
  refine ⟨s(a,x),by simp [tri],?_⟩
  intro he
  have hc := C.card_basicTips a x
  rw [L.first,card_singleton,he] at hc
  exact (by omega : ¬3 ≤ (C.basicTriangles s(x,y)).card) L.long

include h
theorem short_data (he : e ∈ S) (hne : e ≠ f) :
    (C.basicTriangles e).card = 1 ∧ C.BasicKey e r := by
  obtain ⟨hs,a,x,y,u,rfl,rfl,rfl,L⟩ := D
  have hp := C.fan_basic_keys h hs ((L.first_tip u).mpr rfl) ((L.second_tip u).mpr rfl)
  rw [tri,mem_insert,mem_insert,mem_singleton,eq_swap (a := y) (b := a)] at he
  rcases he with rfl|hh|rfl
  · exact ⟨by rw [← C.card_basicTips,L.first,card_singleton],hp.1⟩
  · exact False.elim (hne hh)
  exact ⟨by rw [← C.card_basicTips,L.second,card_singleton],hp.2⟩

theorem unique (D' : C.FanWitness S g q) : f = g ∧ r = q := by
  have eq : f = g := by
    by_contra hn
    have := (D'.short_data h D.long_mem hn).1
    have := D.long_length
    omega
  subst g
  obtain ⟨e,he,hne⟩ := D.short_exists
  obtain ⟨hc,hr⟩ := D.short_data h he hne
  have hq := (D'.short_data h he hne).2
  exact ⟨rfl,by
    by_contra hn
    have := (C.two_basic_iff D.1 he).mp ⟨_,_,hr,hq,hn⟩
    omega⟩

end FanWitness

namespace RegularIndex
variable (X : C.RegularIndex) {i : Fin (singleCount F)}

def fanClass (r : Sym2 V) := univ.filter fun i => ∃ f, C.FanWitness (X.entry i) f r
def repeated := univ.filter fun r => 2 ≤ (X.fanClass r).card
def groupedFans := X.repeated.biUnion X.fanClass

theorem in_class : i ∈ X.fanClass r ↔ ∃ f, C.FanWitness (X.entry i) f r := by
  simp [fanClass]

include h
theorem grouped_count :
    X.groupedFans.card = ∑ r ∈ X.repeated, (X.fanClass r).card := by
  apply card_biUnion
  intro r _ q _ hne
  apply disjoint_left.mpr
  intro i hi hi'
  obtain ⟨f,H⟩ := (X.in_class).mp hi
  obtain ⟨g,D⟩ := (X.in_class).mp hi'
  exact hne (H.unique h D).2

include hi
theorem grouped_remaining : X.groupedFans ⊆ X.remaining := by
  intro i hI
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp hI
  obtain ⟨f,hs,a,x,y,u,heq,_,_,L⟩ := X.in_class.mp hr
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hstrong
  obtain ⟨e,he,H⟩ := (mem_filter.mp hstrong).2
  rw [heq] at he
  exact L.no_unused h hi he H

theorem grouped_paid : X.CanPay X.groupedFans (86 * X.groupedFans.card) := by
  rw [X.grouped_count h,Nat.cast_sum,mul_sum]
  apply X.canPay_many
  intro r hr
  have hn := (mem_filter.mp hr).2
  have HH (i) (hI : i ∈ X.fanClass r) := X.in_class.mp hI
  let L (i) := if hI : i ∈ X.fanClass r then (HH i hI).choose else r
  exact X.repeated_fans h hi (r := r) L
    (fun i hI => by simpa [L,hI] using (HH i hI).choose_spec) hn

end RegularIndex
end
end Tuza.ColorPlan
