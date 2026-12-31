import Tuza.OpposingChoice
import Tuza.OpposingTurn
import Tuza.OpposingSelect
import Tuza.BaseOpening

/-! # The input opposite a choice at an adjacent regular single (Lemma 13.1) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R : Finset (Sym2 V)} {m a b r e f s l t g d : Sym2 V}
  (h : IsOptimal (triangles G) F)

/-- A surviving choice cannot use an input, even if its target belongs to a block. -/
theorem Calls.missed (A : C.Calls g d) (hf : IsFeasible (triangles G) F)
    (L : C.Regular T m R) (hs : Disjoint R (supplement G F)) : d ∉ R := by
  intro hd
  obtain ⟨j,hj,hdj⟩ := mem_biUnion.mp (L.occupied hd)
  have hn := C.calls_free hf A
  obtain ⟨i,hi,_,hdi⟩ := A
  obtain ⟨hi,hic⟩ := mem_filter.mp (C.ordinary hi)
  refine disjoint_left.mp hs hd (mem_sdiff.mpr ⟨mem_biUnion.mpr
    ⟨i,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hic⟩,hdi⟩,?_⟩)
  intro hm
  obtain ⟨p,hp,hdp⟩ := mem_biUnion.mp hm
  obtain rfl := hf.owner (mem_sdiff.mp hj).1 hp hdj (fixed_subset _ hdp)
  exact hn (mem_biUnion.mpr ⟨_,hj,hdp⟩)

namespace GuardAt
variable (J : C.GuardAt S T m R a b r r) (L : C.GuardArm T b r f g t t d)
  (hr : r ∉ extended G F) (ht : t ∉ extended G F)
include J L h hr ht

/-- Either the input blocks one of the two choices or a strict
improvement is possible, including when the input is not ordinary. -/
theorem base_opposite (hdR : d ∉ R) : ∃ x ∈ R.erase m, Tuza.Opposed (F \ C.B) d x := by
  by_contra hn
  have turn {H : GroupFamily (Sym2 V)} (ho : IsOptimal (triangles G) H)
      (hsub : F \ C.B ⊆ H) (hocc : occupied H ⊆ extended G F)
      (hback : d ∈ occupied H → d ∈ occupied (F \ C.B)) :=
    J.turn_priced L h.feasible ho.feasible hsub (fun hm => hr (hocc hm)) (fun hm => ht (hocc hm))
      (J.regular.avoid_if_no_opposite h.feasible ho.feasible hsub (C.calls_free h.feasible L.source)
        hback hn) hdR (ne_of_mem_of_not_mem L.source.extended_mem hr)
        (ne_of_mem_of_not_mem L.source.extended_mem ht)
  have hdo : d ∈ occupied (F \ C.B) := by
    by_contra hdn
    obtain ⟨H,ho,hsub,hocc,hout⟩ := C.expose_sparse h (R := {d}) (by
      intro i _
      exact (card_le_card inter_subset_left).trans (card_singleton _).le)
    have hd := hout d (by simp) hdn
    obtain ⟨A,hA,hcost,_⟩ := turn ho hsub hocc (fun hm => False.elim (hd hm))
    rw [ite_eq_right hd] at hcost
    have hmax := ho.maximal hA
    omega
  obtain ⟨e,he,hea,hem,p,s,k,W,hrk,hkt⟩ := J.select_off h L.demand L.tag L.triad L.distinct
  have hsp := OrdinarySpoke.of_occupied h.feasible hdo (C.calls_free h.feasible L.source)
  have hpd : p ≠ d := fun hh =>
    hn (J.regular.witness_conflict h he hem (hh ▸ W) hsp hdR)
  obtain ⟨H,ho,hsub,hocc,hs⟩ := C.expose_tagged h W.tag
  obtain ⟨B,hB,hcost,hb,hos,hole⟩ := turn ho hsub hocc (fun _ => hdo)
  have hsB : s ∉ occupied B := by
    intro hm
    have hs' := hos hm
    have hsd := ne_of_mem_of_not_mem hdo (C.tag_out h.feasible W.tag)
    have hsr := (C.tag_separation h.feasible J.tag W.tag hrk).1
    have hst := (C.tag_separation h.feasible W.tag L.tag hkt).1
    simp only [mem_insert] at hs'
    grind only
  have hpB : p ∉ bases B := by
    intro hm
    exact C.retain_nonbase ho.feasible hsub (Subset.refl _) W.partner
      ((mem_insert.mp (hb hm)).resolve_left hpd)
  have huse : Disjoint ({e,p,s} : Finset _) (occupied B) ∨ HasPartner B {e,p,s} := by
    refine hB.free_or_partner ?_ hpB
    intro x hx hxo
    have hn := hole e he hea hem
    simp only [mem_insert,mem_singleton] at hx
    grind only
  have hp : IsPacking (triangles G) {{e,p,s}} :=
    (empty_packing _).insert W.triangle (by simp)
  have hmax := ho.free_gain (triangles_triple G) hB hp (by simpa using huse)
  rw [card_singleton] at hmax
  split at hcost <;> omega

end GuardAt

/-- Lemma 13.1. The ordinary choice must use a spoke opposite d.
In particular the target cannot be a block. -/
theorem CommonContact.base_opposite (W : C.CommonContact S T a b r)
    (h : IsOptimal (triangles G) F) (hr : r ∉ extended G F)
    (L : C.Regular T m R) (hs : Disjoint R (supplement G F))
    (hf : f ∈ S) (hfa : f ≠ a) (hc : C.Calls g d)
    (ht : t ∉ extended G F) (hJ : {f,g,t} ∈ triangles G) (hrt : r ≠ t) :
    ∃ x ∈ R.erase m, Tuza.Opposed (F \ C.B) d x :=
  (W.swap.guard L (k := r) (.inl ⟨hr,rfl⟩)).base_opposite h
    (show C.GuardArm S a r f g t t d from ⟨hf,hfa,hJ,hc,.inl ⟨ht,rfl⟩,hrt⟩)
    hr ht (hc.missed h.feasible L hs)

end Tuza.ColorPlan
