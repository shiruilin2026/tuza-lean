import Tuza.OpposingBase
import Tuza.OptionLengths

/-! # At most two exterior options of different red (Lemma 13.1) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R : Finset (Sym2 V)} {m a b r f d d' g g' x : Sym2 V}

/-- On the page missing the choice spoke, both opposing inputs
would have to occur. The inputs therefore intersect in a vertex. -/
theorem OrdinarySpoke.opposed_meet (A : C.OrdinarySpoke x)
    (h : IsFeasible (triangles G) F) (hd : Tuza.Opposed (F \ C.B) d x)
    (hd' : Tuza.Opposed (F \ C.B) d' x) : ¬ Apart d d' := by
  obtain ⟨_,_,_,hx⟩ := A
  obtain ⟨i,hi,_,hxi,hall⟩ := hd
  obtain ⟨j,hj,_,hxj,hall'⟩ := hd'
  obtain rfl := h.owner (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 hxi hxj
  obtain ⟨p,hp,hpn⟩ := (h.mono sdiff_subset).avoid_noncore hx _ hi
  have hn := disjoint_singleton_left.mp hpn
  obtain ⟨v,hv,hv'⟩ := common_vertex_in_triangle
    ((h.valid _ (mem_sdiff.mp hi).1).subset hp) ((hall p hp).resolve_right hn)
    ((hall' p hp).resolve_right hn)
  exact fun ha => ha v hv hv'

namespace CommonContact
variable (W : C.CommonContact S T a b r)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hr : r ∉ extended G F) (L : C.Regular T m R)
    (hs : Disjoint R (supplement G F)) (hf : f ∈ S) (hfa : f ≠ a)
include W h hinj hr L hs hf hfa

theorem options_erase : ((C.exteriorOptions f).erase r).card ≤ 2 := by
  classical
  let : Nonempty (Sym2 V) := ⟨r⟩
  have select (t) (ht : t ∈ (C.exteriorOptions f).erase r) :
      ∃ g d x, C.Calls g d ∧ {f,g,t} ∈ triangles G ∧ x ∈ R.erase m ∧
        Tuza.Opposed (F \ C.B) d x := by
    obtain ⟨hne,hm⟩ := mem_erase.mp ht
    have B := mem_exteriorOptions.mp hm
    obtain ⟨g,d,hc,hJ⟩ := B.triangle
    obtain ⟨x,hx,hopp⟩ := W.base_opposite h hr L hs hf hfa hc B.1 hJ hne.symm
    exact ⟨g,d,x,hc,hJ,hx,hopp⟩
  choose! g d x hc hJ hx hopp using select
  rw [← L.count]
  refine card_le_card_of_injOn x (fun t ht => hx t ht) ?_
  intro t ht u hu htu
  by_contra hn
  have ht' := (mem_exteriorOptions.mp (mem_erase.mp ht).2).1
  have hu' := (mem_exteriorOptions.mp (mem_erase.mp hu).2).1
  have hap := C.same_edge_inputs_of_tags h hinj (hJ t ht) (hJ u hu) rfl rfl (hc t ht) (hc u hu)
    (.inl ht') (.inl hu') (.inl ⟨ht',rfl⟩) (.inl ⟨hu',rfl⟩) hn
  exact (L.spoke (hx t ht)).opposed_meet h.feasible (hopp t ht) (htu.symm ▸ hopp u hu) hap

theorem exterior_bound : (C.exteriorBases f).card ≤ 3 ∧
    (3 ≤ (C.exteriorBases f).card → C.ExteriorOption f r) := by
  rw [← card_exteriorOptions W.first hf]
  have hh := W.options_erase h hinj hr L hs hf hfa
  rw [card_erase_eq_ite] at hh
  split at hh
  · rename_i hr'
    exact ⟨by omega,fun _ => mem_exteriorOptions.mp hr'⟩
  omega

end CommonContact

theorem RegularIndex.enabled_exterior_bound (X : C.RegularIndex) (P : X.Plans) {t : X.sites}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (W : C.CommonContact S (X.single t) a b r) (hr : r ∉ extended G F)
    (hp : 0 < P.p t) (hf : f ∈ S) (hfa : f ≠ a) :
    (C.exteriorBases f).card ≤ 3 ∧
    (3 ≤ (C.exteriorBases f).card → C.ExteriorOption f r) := by
  obtain ⟨q,rfl,_⟩ := P.enabled_choice hp
  exact W.exterior_bound h hinj hr (X.regular q) (X.survives q) hf hfa

end Tuza.ColorPlan
