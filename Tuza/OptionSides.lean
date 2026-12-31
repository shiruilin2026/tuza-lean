import Tuza.JoinDifferent
import Tuza.PriorityPL

/-! # Priority endpoints with two or more exterior options (§9.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ : V}

structure OptionSide (C : ColorPlan G F) (S : Finset (Sym2 V)) (f e : Sym2 V) : Prop where
  empty : C.NoBasicOff S f
  edge : e ∈ S
  other : e ≠ f
  two : Two (C.ExteriorOption e)

theorem PriorityBC.side (A : C.PriorityBC S f) : ∃ e, C.OptionSide S f e := by
  obtain ⟨e,he,hn,ht⟩ := A.options
  exact ⟨_,A.empty,he,hn,ht⟩

theorem SideBase.exterior (A : C.SideBase S f e a d r) (hr : r ∉ extended G F) :
    C.ExteriorOption e r :=
  ⟨hr,a,d,r,A.call,.inl ⟨hr,rfl⟩,A.red,A.triangle⟩

theorem OptionSide.away (A : C.OptionSide S f e) (t : Sym2 V) :
    ∃ a d r, C.SideBase S f e a d r ∧ r ∉ extended G F ∧ r ≠ t := by
  obtain ⟨r,hr,hne⟩ := A.two.avoid t
  obtain ⟨a,d,hh⟩ := hr.side A.edge A.other
  exact ⟨a,d,r,hh,hr.1,hne⟩

include h in
theorem NoBasicOff.quiet (A : C.NoBasicOff S f) : QuietSides F G S f :=
  fun e he hn _ ht a ha _ hr hh =>
    A e he hn _ ⟨hr,a,C.single_nonbase h.feasible ht ha,hh⟩

theorem Calls.same_base (A : C.Calls f d) (B : C.Calls f l) (hf : IsFeasible (triangles G) F) :
    d = l := by
  obtain ⟨i,hi,hfi,hdi⟩ := A.source (show F \ C.B ⊆ F from sdiff_subset)
  obtain ⟨j,hj,hfj,hlj⟩ := B.source (show F \ C.B ⊆ F from sdiff_subset)
  obtain ⟨hi,hic⟩ := mem_filter.mp hi
  obtain rfl := hf.owner hi (mem_filter.mp hj).1 (fixed_subset _ hfi) (fixed_subset _ hfj)
  exact card_le_one.mp ((hf.valid _ hi).closings_card hic) _ hdi _ hlj

include h hinj in
theorem SideBase.apart (A : C.SideBase S f e a d r) (B : C.SideBase S f e b l s)
    (hr : r ∉ extended G F) (hs : s ∉ extended G F) (hne : r ≠ s) : Apart d l :=
  C.same_edge_inputs_of_tags h hinj A.triangle B.triangle rfl rfl A.call B.call
    A.red B.red (.inl ⟨hr,rfl⟩) (.inl ⟨hs,rfl⟩) hne

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t) (A : C.OptionSide S f e)
include J A h hinj

theorem no_three_options (B : C.SideBase T g k b l s) (hs : s ∉ extended G F) (hst : s ≠ t) :
    ¬ Three (C.ExteriorOption e) := by
  rintro ⟨r,q,p,hr,hq,hp,h₁,h₂,h₃⟩
  have P := J.fixed_room h B.contact A.empty hs hst A.edge A.other
  obtain ⟨_,_,_,_,_,_,H,H',h₄,h₅,hd,he⟩ := P.pair h hinj A.edge A.other
    ⟨r,q,p,hr.2,hq.2,hp.2,h₁,h₂,h₃⟩
  exact J.no_two_retained h hinj H H' B hs hst h₄ h₅ hd (.inl he)

theorem option_collision (B : C.SideBase T g k b l s) (hs : s ∉ extended G F) (hst : s ≠ t) :
    ∃ a d r, C.SideBase S f e a d r ∧ r ∉ extended G F ∧ (r = t ∨ r = s ∨ a = b) := by
  obtain ⟨r,p,hr,hp,hne⟩ := A.two
  obtain ⟨a,d,U⟩ := hr.side A.edge A.other
  obtain ⟨a',d',V⟩ := hp.side A.edge A.other
  by_cases h₁ : r = t ∨ r = s ∨ a = b
  · exact ⟨_,_,_,U,hr.1,h₁⟩
  by_cases h₂ : p = t ∨ p = s ∨ a' = b
  · exact ⟨_,_,_,V,hp.1,h₂⟩
  push Not at h₁ h₂
  exact (J.no_two_retained h hinj U V B hs hst ⟨h₁.1,h₁.2.1,h₁.2.2⟩
    ⟨h₂.1,h₂.2.1,h₂.2.2⟩ (U.apart h hinj V hr.1 hp.1 hne) (.inl hne)).elim

end PriorityJoin
end Tuza.ColorPlan

