import Tuza.MergedRow

/-! # Exterior options on joined singles cannot share a base endpoint -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P : Finset (Finset (Sym2 V))} {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z q : V} {p : PageGroup (Sym2 V)}

omit [DecidableEq V] [Fintype V] in
theorem mk_from_mem (hu : u ∈ e) : ∃ v, e = s(u,v) := by
  induction e using Sym2.ind with
  | h a b =>
    rcases Sym2.mem_iff.mp hu with rfl|rfl
    · exact ⟨_,rfl⟩
    · exact ⟨_,Sym2.eq_swap⟩

include h hinj in
theorem MergedRequests.shared (A : C.MergedRequests D P f g r) (hr : r ∉ extended G F)
    (hf : C.Calls f d) (hg : C.Calls g e) (hne : f ≠ g) : Apart f g := by
  have hcl := A.two_bases h hinj hf hg (.of_out hr) (.of_out hr) hne
  have hde : d ≠ e := by
    rintro rfl
    exact hne (hf.same_input hg h.feasible hinj)
  by_cases ha : Apart d e
  · intro u hu hu'
    obtain ⟨v,rfl⟩ := mk_from_mem hu
    obtain ⟨w,rfl⟩ := mk_from_mem hu'
    obtain ⟨p,hp,hd,he⟩ := hcl.target
    obtain ⟨i,hi,hfi,hdi⟩ := hf.source (Subset.refl _)
    obtain ⟨j,hj,hgj,hej⟩ := hg.source (Subset.refl _)
    have hij : i ≠ j := by
      intro heq
      subst j
      obtain ⟨hi,hic⟩ := mem_filter.mp hi
      exact hde (card_le_one.mp ((h.feasible.valid _ (mem_sdiff.mp hi).1).closings_card hic)
        _ hdi _ hej)
    induction d using Sym2.ind with | h x y =>
    induction e using Sym2.ind with | h z q =>
    rcases zone_cross h.feasible hp hd he ha with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact A.joint_row h hr hi hj hp hfi hgj hdi hej hd he hij hx hy
    rw [Sym2.eq_swap (a := z) (b := q)] at hej he
    exact A.joint_row h hr hi hj hp hfi hgj hdi hej hd he hij hx hy
  exact hf.bases_apart hg h.feasible hde ha

end Tuza.ColorPlan

