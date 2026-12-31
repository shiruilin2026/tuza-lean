import Tuza.MultipleJoint

/-! # The exterior-contact payment on a demand -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open scoped Classical BigOperators
open Tuza.Tickets
open Tuza.Credits (bit halfPow)
noncomputable section

def outerTests (C : ColorPlan G F) (e : Sym2 V) :=
  C.blue.filter fun a => ∃ r ∉ extended G F, {e,a,r} ∈ triangles G

theorem outerTests_spec (C : ColorPlan G F) (e : Sym2 V) : C.Tests e (C.outerTests e) := by
  intro a ha
  obtain ⟨ha,r,hr,ht⟩ := mem_filter.mp ha
  exact ⟨ha,r,.inl hr,ht⟩

theorem outerTests_card (C : ColorPlan G F) (e : Sym2 V) :
    (C.outerTests e).card ≤ (C.basicTriangles e).card + (C.exteriorBases e).card := by
  have H (a) (ha : a ∈ C.outerTests e) :
      ∃ r ∉ extended G F, {e,a,r} ∈ C.basicTriangles e ∪ C.exteriorBases e ∧
        {e,a,r} ∈ triangles G := by
    obtain ⟨ha,r,hr,ht⟩ := mem_filter.mp ha
    refine ⟨_,hr,?_,ht⟩
    by_cases hb : a ∈ bases (F \ C.B)
    · obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hb
      have hrel := C.released_base hi ha hpi
      obtain ⟨d,hd,_⟩ := C.input _ hrel
      exact mem_union_right _ (mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr
        ⟨ht,a,d,r,⟨i,hrel,hpi,hd⟩,.inl hr,rfl⟩,_,by simp,hr⟩)
    exact mem_union_left _ (C.mem_basicTriangles.mpr
      ⟨ht,_,mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,hb⟩,_,hr,rfl⟩)
  choose r hr ht hu using H
  refine le_trans (card_le_card_of_injOn
    (fun a => ({e,a,if ha : a ∈ C.outerTests e then r a ha else e} : Finset _)) ?_ ?_)
    (card_union_le _ _)
  · intro a ha
    have ha' : a ∈ C.outerTests e := ha
    simpa only [ha',↓reduceDIte,mem_coe] using ht a ha
  intro a ha b hb he
  have ha' : a ∈ C.outerTests e := ha
  have hb' : b ∈ C.outerTests e := hb
  simp only [ha',hb',↓reduceDIte] at he
  have hm : a ∈ ({e,b,r b hb} : Finset _) := by rw [← he]; simp
  rw [mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with hh|hh|hh
  · subst a
    have hcard := triangles_triple G _ (hu e ha)
    rw [insert_idem] at hcard
    have hle := card_le_two (a := e) (b := r e ha)
    omega
  · exact hh
  exact False.elim (hr b hb (hh ▸ mem_union_left _ (in_old_support
    (mem_sdiff.mp (mem_filter.mp ha').1).1)))

theorem outerTests_rate (hf : IsFeasible (triangles G) F) (he : e ∈ G.edgeSet)
    {n : ℕ} (hc : (C.basicTriangles e).card + (C.exteriorBases e).card ≤ n) :
    mass (longTake e (C.outerTests e)) ≤ 1/2 - halfPow (n+1) :=
  (longTake_bound hf he (C.outerTests_spec _)).trans (sub_le_sub_left
    (Credits.halfPow_anti (Nat.succ_le_succ ((C.outerTests_card _).trans hc))) _)

theorem ExteriorOption.taken (B : C.ExteriorOption e r) (hf : IsFeasible (triangles G) F)
    {c : V → Bool} (hc : Cut.same c e = false) (hr : Cut.same c r = true) :
    longTake e (C.outerTests e) c := by
  obtain ⟨a,d,ha,ht⟩ := B.triangle
  refine ⟨a,mem_filter.mpr ⟨ha.blue hf,r,B.1,ht⟩,hc,?_⟩
  obtain ⟨x,y,z,rfl,rfl,rfl,_⟩ := named_contact ht rfl
  simp at hr
  simpa [hr] using hc

end
end Tuza.ColorPlan
