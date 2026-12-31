import Tuza.ExteriorKeys
import Tuza.ManyPartners
import Tuza.ListTriple
import Tuza.RegularKeys
import Tuza.PairFrame

/-! # Exchanges for two witnesses of distinct classes (§6.1)

Either insert the two witnesses, or insert the ordinary choice and
the first witness while earning a point from the second witness.
The second argument allows a repeated book partner.
-/
namespace Tuza
open Finset Sym2

section General
variable {E : Type*} [DecidableEq E] {H Q : Finset (Finset E)}
  {F : GroupFamily E} {S T U X : Finset E} {e a f g r t : E}

/-- Replacing a single by two new triangles and using Q as witnesses
requires at least three plus the number of witnesses in requests. -/
theorem IsOptimal.opposite_trade (h : IsOptimal H F) (h3 : TripleSystem H)
    (hs : {S} ∈ F) (ht : T ∈ H) (hu : U ∈ H) (htu : Disjoint T U)
    (hq : IsPacking H Q) (hd : Disjoint (T ∪ U) (Q.biUnion id))
    (hpartner : ∀ t ∈ Q, HasPartner (F \ {{S}}) t)
    (ho : ∀ e ∈ T ∪ U, e ∈ occupied F → e ∈ S ∨ e ∈ X)
    (hsize : X.card < 3 + Q.card) : ¬ Avoidable F X := by
  intro hav
  have hp : IsPacking H {T,U} :=
    ((empty_packing _).insert hu (by simp)).insert ht (by simpa using htu)
  have hne : T ≠ U := by
    obtain ⟨e,he⟩ := h3.ne ht
    exact fun heq => disjoint_left.mp htu he (heq ▸ he)
  have hlt : score {{S}} + (X ∩ occupied (F \ {{S}})).card < 3 * (#({T,U} : Finset _)) + Q.card := by
    have hle : (X ∩ occupied (F \ {{S}})).card ≤ X.card := card_le_card inter_subset_left
    rw [score_single,card_pair hne]
    omega
  refine h.many_avoidable h3 (singleton_subset_iff.mpr hs) hp hq (by simpa using hd)
    (fun g hg => hav g (mem_sdiff.mp hg).1) ?_ hpartner hlt.le (.inr hlt)
  simpa using ho

/-- Distinct spoke partners in such an exchange must use the same book. -/
theorem IsOptimal.same_spoke_book (h : IsOptimal H F) (h3 : TripleSystem H)
    (hs : {S} ∈ F) (he : e ∈ S) (ha : a ∈ S)
    (ht : {e,f,r} ∈ H) (hu : {a,g,t} ∈ H) (htu : Disjoint ({e,f,r} : Finset E) {a,g,t})
    (hr : r ∉ occupied F) (ht' : t ∉ occupied F) (hf : f ∉ core F) (hg : g ∉ core F)
    {b : PageGroup E} (hb : b ∈ F) (hfb : f ∈ support b) : g ∈ support b := by
  have hbad : ¬ Avoidable F {f,g} := by
    refine h.opposite_trade h3 hs ht hu htu (empty_packing _) (by simp)
      (by simp) ?_ (lt_of_le_of_lt card_le_two (by simp))
    intro x hx hxo
    simp only [mem_union,mem_insert,mem_singleton] at hx ⊢
    grind only
  by_contra hgn
  apply hbad
  intro k hk
  by_cases hkb : k = b
  · subst k
    obtain ⟨u,hu,hdu⟩ := h.feasible.avoid_noncore hf b hb
    exact ⟨u,hu,disjoint_insert_left.mpr ⟨disjoint_singleton_left.mp hdu,
      disjoint_singleton_left.mpr fun hgu => hgn (subset_support hu hgu)⟩⟩
  obtain ⟨u,hu,hdu⟩ := h.feasible.avoid_noncore hg k hk
  exact ⟨u,hu,disjoint_insert_left.mpr ⟨fun hfu => hkb
    (h.feasible.owner hk hb (subset_support hu hfu) hfb),hdu⟩⟩

end General

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)}
  {e a f g r t k l : Sym2 V} {x y z d : V} {i j : PageGroup (Sym2 V)}

namespace ColorPlan

theorem OrdinarySpoke.nonbase {C : ColorPlan G F} (hf : C.OrdinarySpoke f) :
    f ∈ occupied (F \ C.B) \ bases (F \ C.B) := by
  obtain ⟨b,hb,hfb,hn⟩ := hf
  refine mem_sdiff.mpr ⟨support_subset_occupied (mem_filter.mp hb).1 hfb,?_⟩
  intro hm
  obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hm
  exact hn (mem_biUnion.mpr ⟨_,(mem_filter.mp hi).1,hfi⟩)

variable (C : ColorPlan G F)

/-- The two tags are freed simultaneously and both witnesses become
eligible at their ordinary partners. In particular the witnesses are
edge-disjoint, without any prior condition on their tips. -/
theorem expose_opposite (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (ha : a ∈ S) (hne : e ≠ a)
    (ht : {e,f,r} ∈ triangles G) (hu : {a,g,t} ∈ triangles G)
    (hf : f ∈ occupied (F \ C.B) \ bases (F \ C.B))
    (hg : g ∈ occupied (F \ C.B) \ bases (F \ C.B))
    (hr : C.Tag r k) (ht' : C.Tag t l) (hkl : k ≠ l) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧ r ∉ occupied H ∧ t ∉ occupied H ∧
      Disjoint ({e,f,r} : Finset _) {a,g,t} ∧ HasPartner (H \ {{S}}) {a,g,t} := by
  obtain ⟨H,ho,hsub,hrH,htH,_⟩ := C.expose_two_classes h
    (C.tag_out h.feasible hr) (C.tag_out h.feasible ht') hr ht' hkl
    (X := ∅) (by simp) (by simp) (by simp)
  have hsH := hsub (C.single_ordinary hs)
  obtain ⟨_,w,hw,hwS,hwT,hpartner⟩ := C.lift_loose ho.feasible
    (C.single_ordinary hs) hsub ha hg htH hu
  have hwe := partner_of_same_red hwT hu
  subst w
  refine ⟨H,ho,hsub,hrH,htH,?_,hpartner⟩
  have hfS := C.tagged_partner_out h.feasible hs he ht hr
  have hrt := (C.tag_separation h.feasible hr ht' hkl).1
  have hfg : f ≠ g := fun heq => ho.no_common_partner_edge hsH he ha hne hfS hrH htH hrt ht
    (by rw [heq]; exact hu)
  have heH := IsFeasible.single_sub hsH he
  have haH := IsFeasible.single_sub hsH ha
  have hfH := occupied_mono hsub (mem_sdiff.mp hf).1
  refine disjoint_left.mpr fun u h₁ h₂ => ?_
  simp only [mem_insert,mem_singleton] at h₁ h₂
  grind only

end ColorPlan
end Tuza
