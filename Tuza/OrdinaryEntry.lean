import Tuza.OrdinaryRates
import Tuza.WeakOverlap

/-! # Turning the actual basic contacts into matched payment pairs (§14) -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {d p q t : Sym2 V}

structure Primary (C : ColorPlan G F) (e f r : Sym2 V) : Prop where
  triangle : {e,f,r} ∈ triangles G
  partner : f ∈ occupied (F \ C.B) \ bases (F \ C.B)
  outer : r ∉ extended G F

theorem BasicKey.primary (A : C.BasicKey e r) : ∃ f, C.Primary e f r := by
  obtain ⟨hr,f,hf,ht⟩ := A
  exact ⟨f,ht,hf,hr⟩

namespace Primary
variable (A : C.Primary e f r)
include A

theorem basic : {e,f,r} ∈ C.basicTriangles e :=
  C.mem_basicTriangles.mpr ⟨A.triangle,f,A.partner,r,A.outer,rfl⟩

theorem key : C.BasicKey e r := ⟨A.outer,f,A.partner,A.triangle⟩

theorem trial : C.Trial e f := ⟨C.nonbase_blue A.partner,r,.inl A.outer,A.triangle⟩

theorem tag : C.Tag r r := .inl ⟨A.outer,rfl⟩

theorem singleton (hl : C.basicSize e = 1) (ht : T ∈ C.basicTriangles e) : T = {e,f,r} :=
  card_le_one.mp hl.le _ ht _ A.basic

include h

theorem other (hs : {S} ∈ F) (he : e ∈ S) :
    C.OrdinarySpoke f ∨ SinglePartner F S {e,f,r} := by
  obtain ⟨i,hb,hf⟩ := mem_biUnion.mp (mem_sdiff.mp A.partner).1
  have hiF := (mem_sdiff.mp hb).1
  rcases h.feasible.valid _ hiF with ⟨U,_,rfl⟩|⟨U,_,W,_,hn,_,rfl⟩
  · rw [support_singleton] at hf
    exact .inr ⟨U,hiF,fun hS => C.tagged_partner_out h.feasible hs he A.triangle
      A.tag (hS ▸ hf),not_disjoint_iff.mpr ⟨f,by simp,hf⟩⟩
  have hiB : ({U,W} : PageGroup _) ∈ books (F \ C.B) := mem_filter.mpr ⟨hb,card_pair hn⟩
  refine .inl ⟨_,hiB,hf,?_⟩
  intro hm
  obtain ⟨j,hj,hej⟩ := mem_biUnion.mp hm
  obtain rfl := h.feasible.owner (mem_sdiff.mp hj).1 hiF (fixed_subset _ hej) hf
  exact (mem_sdiff.mp A.partner).2 (mem_biUnion.mpr ⟨_,hiB,hej⟩)

theorem red_diff (B : C.Primary g d r) (hs : {S} ∈ F) (he : e ∈ S)
    (hg : g ∈ S) (hne : e ≠ g) : ({e,f,r} : Finset _) ≠ {g,d,r} := by
  intro hh
  have hm : e ∈ ({g,d,r} : Finset _) := by rw [← hh]; simp
  rw [mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with hh|hh|hh
  · exact hne hh
  · exact C.tagged_partner_out h.feasible hs hg B.triangle B.tag (hh ▸ he)
  exact C.tag_out h.feasible A.tag (IsFeasible.single_sub (C.single_ordinary hs) (hh ▸ he))

theorem spoke_long (hs : {S} ∈ F) (he : e ∈ S) (hg : g ∈ S) (hge : 2 ≤ C.basicSize g)
    (hl : C.basicSize e = 1) (hf : C.OrdinarySpoke f) : C.HasSingleContact S g :=
  long_designation h hs hg he hge hl ⟨A.triangle,f,r,hf,A.outer,rfl⟩

end Primary

namespace ThreeLists
variable (D : C.ThreeLists S e f g r r)
include D h

theorem no_long_key : ¬C.AnyKey e r := fun H =>
  C.exterior_pair h D.single D.long D.first D.second D.ef D.eg D.fg H
    D.left.any D.right.any D.left.1

theorem no_long_base (A : C.Primary f p r) (hp : C.OrdinarySpoke p) :
    ∀ k, ¬C.BaseKey e k := by
  rintro k ⟨b,d,t,hb,ht,ht',hu⟩
  have heq := C.base_spoke_class h D.single D.long D.first D.ef hu A.triangle rfl rfl
    hb ht' ht A.tag (mem_sdiff.mp A.partner).1 (by obtain ⟨_,_,_,hn⟩ := hp; exact hn)
  subst k
  exact D.no_long_key h (.inr ⟨b,d,t,hb,ht,ht',hu⟩)

end ThreeLists
end
end Tuza.ColorPlan
