import Tuza.OpposingChoice
import Tuza.OpposingSelect
import Tuza.DominateTrade
import Tuza.MergedRequests

/-! # Any short spoke of different red constrains a neighboring choice (§13) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R : Finset (Sym2 V)} {m a b r e f g t d s k : Sym2 V}

namespace GuardAt
variable (J : C.GuardAt S T m R a b r r) (h : IsOptimal (triangles G) F)
    (hr : r ∉ extended G F) (hf : f ∈ T) (hfb : f ≠ b)
    (hd : C.OrdinarySpoke d) (ht : t ∉ extended G F) (hA : {f,d,t} ∈ triangles G)
    (hrt : r ≠ t)
include J h hr hf hfb hd ht hA hrt

omit hr in
theorem short_pack (hdR : d ∉ R) :
    IsPacking (triangles G) {R,{a,b,r},{f,d,t}} ∧
      ({R,{a,b,r},{f,d,t}} : Finset (Finset (Sym2 V))).card = 3 := by
  have hro := C.tag_out h.feasible J.tag
  have hto := C.tag_out h.feasible (z := t) (l' := t) (.inl ⟨ht,rfl⟩)
  have hao := IsFeasible.single_sub (C.single_ordinary J.regular.single) J.first
  have hbo := IsFeasible.single_sub (C.single_ordinary J.other) J.second
  have hfo := IsFeasible.single_sub (C.single_ordinary J.other) hf
  have hdo := (mem_sdiff.mp hd.nonbase).1
  have hda : d ≠ a := fun hh => hd.off_ordinary_core
    (mem_biUnion.mpr ⟨_,C.single_ordinary J.regular.single,by rw [fixed_single,hh]; exact J.first⟩)
  have hdb : d ≠ b := fun hh => hd.off_ordinary_core
    (mem_biUnion.mpr ⟨_,C.single_ordinary J.other,by rw [fixed_single,hh]; exact J.second⟩)
  have hfa : f ≠ a := fun hh => disjoint_right.mp (J.sep h.feasible) hf (hh.symm ▸ J.first)
  have htR : t ∉ R := fun hm => hto (J.regular.occupied hm)
  have hfR := J.cross h.feasible hf
  refine three_disjoint J.regular.triangle J.triad hA (J.initial h.feasible) ?_ ?_
  · exact disjoint_right.mpr fun e he => by
      simp only [mem_insert,mem_singleton] at he
      grind only
  refine disjoint_left.mpr fun e he he' => ?_
  simp only [mem_insert,mem_singleton] at he he'
  grind only

theorem short_opposite (hdR : d ∉ R) : ∃ x ∈ R.erase m, Tuza.Opposed (F \ C.B) d x := by
  by_contra hn
  have htag : C.Tag t t := .inl ⟨ht,rfl⟩
  obtain ⟨e,he,hea,hem,p,s,k,W,hrk,hkt⟩ := J.select_off h hf htag hA hrt
  obtain ⟨H,ho,hsub,hocc,hs⟩ := C.expose_tagged h W.tag
  obtain ⟨hZ,hZ6⟩ := J.deleted hsub
  obtain ⟨hp,hp3⟩ := J.short_pack h hf hfb hd ht hA hrt hdR
  have hdo := (mem_sdiff.mp hd.nonbase).1
  have hav := J.regular.avoid_if_no_opposite h.feasible ho.feasible hsub hd.off_ordinary_core
    (fun _ => hdo) hn
  let Z : GroupFamily (Sym2 V) := {{S},{T}}
  have hS : S ⊆ occupied Z := IsFeasible.single_sub (by simp [Z])
  have hT : T ⊆ occupied Z := IsFeasible.single_sub (by simp [Z])
  have ha := hS J.first
  have hb := hT J.second
  have hf' := hT hf
  have hm := hS J.regular.unused
  have hr' : r ∉ occupied H := fun hh => hr (hocc hh)
  have ht' : t ∉ occupied H := fun hh => ht (hocc hh)
  have hsize : (insert d (R.erase m)).card ≤ 3 :=
    (card_insert_le _ _).trans (by rw [J.regular.count])
  refine ho.last_witness (triangles_triple G) hZ hp ?_ (by rw [hp3,hZ6]; omega) W.triangle
    (C.retain_nonbase ho.feasible hsub (Subset.refl _) W.partner) ?_ ?_ hav
  · intro x hx ho'
    change x ∈ occupied Z ∨ x ∈ _
    simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union,mem_insert,mem_singleton] at hx
    rw [mem_insert,mem_erase]
    grind only
  · have hns := disjoint_left.mp (ho.feasible.disjoint_parts hZ) (hS he)
    have heR : e ∉ R := fun he' => hem (J.regular.only_single he'
      (mem_biUnion.mpr ⟨_,C.single_ordinary J.regular.single,by simpa using he⟩))
    have heH := occupied_mono hZ (hS he)
    have heb := disjoint_left.mp (J.sep h.feasible) he
    have hb' := J.second
    have hed : e ≠ d := fun hh => hd.off_ordinary_core
      (mem_biUnion.mpr ⟨_,C.single_ordinary J.regular.single,by rw [fixed_single,← hh]; exact he⟩)
    simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union,mem_insert,mem_singleton]
    grind only
  · have hso := C.tag_out h.feasible W.tag
    have hsR : s ∉ R := fun he' => hso (J.regular.occupied he')
    have hns : s ∉ occupied (H \ {{S},{T}}) := fun hh => hs (in_old_support hh)
    have hsr := (C.tag_separation h.feasible J.tag W.tag hrk).1
    have hst := (C.tag_separation h.feasible W.tag htag hkt).1
    have hao := IsFeasible.single_sub (C.single_ordinary J.regular.single) J.first
    have hbo := IsFeasible.single_sub (C.single_ordinary J.other) J.second
    have hfo := IsFeasible.single_sub (C.single_ordinary J.other) hf
    simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union,mem_insert,mem_singleton]
    grind only

end GuardAt

theorem CommonContact.short_conflict (W : C.CommonContact S T a b r)
    (h : IsOptimal (triangles G) F) (hr : r ∉ extended G F) (L : C.Regular T m R)
    (hf : f ∈ S) (hfa : f ≠ a) (hd : C.OrdinarySpoke d)
    (ht : t ∉ extended G F) (hA : {f,d,t} ∈ triangles G) (hrt : r ≠ t) :
    ∃ x ∈ R.erase m, x ∈ C.conflictSet d := by
  by_cases hh : d ∈ R
  · have hn : d ≠ m := fun he => hd.off_ordinary_core
      (mem_biUnion.mpr ⟨_,C.single_ordinary L.single,by rw [fixed_single,he]; exact L.unused⟩)
    exact ⟨_,mem_erase.mpr ⟨hn,hh⟩,mem_conflictSet.mpr (.inl rfl)⟩
  obtain ⟨x,hx,hopp⟩ := (W.swap.guard L (k := r) (.inl ⟨hr,rfl⟩)).short_opposite h hr
    hf hfa hd ht hA hrt hh
  exact ⟨x,hx,mem_conflictSet.mpr (.inr ⟨(L.spoke hx).off_ordinary_core,hopp⟩)⟩

end Tuza.ColorPlan
