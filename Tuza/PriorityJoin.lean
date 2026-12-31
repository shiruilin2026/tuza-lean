import Tuza.MergedShared
import Tuza.GiantLists

/-! # Two priority edges joined by an exterior contact (§9.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

structure PriorityJoin (C : ColorPlan G F) (S T : Finset (Sym2 V)) (f g t : Sym2 V) : Prop where
  left : {S} ∈ F
  right : {T} ∈ F
  first : f ∈ S
  second : g ∈ T
  outer : t ∉ extended G F
  contact : {f,g,t} ∈ triangles G

/-- A book contact off the priority edge, with its red and partner
edges specified. -/
structure SideContact (C : ColorPlan G F) (S : Finset (Sym2 V)) (f e a r : Sym2 V) : Prop where
  edge : e ∈ S
  other : e ≠ f
  triangle : {e,a,r} ∈ triangles G
  partner : ∃ i ∈ books (F \ C.B), a ∈ support i
  red : C.Red r

structure SideBase (C : ColorPlan G F) (S : Finset (Sym2 V)) (f e a d r : Sym2 V) : Prop where
  edge : e ∈ S
  other : e ≠ f
  triangle : {e,a,r} ∈ triangles G
  call : C.Calls a d
  red : C.Red r

theorem SideBase.contact (A : C.SideBase S f e a d r) : C.SideContact S f e a r := by
  obtain ⟨i,hi,ha,_⟩ := A.call
  exact ⟨A.edge,A.other,A.triangle,⟨_,C.ordinary hi,fixed_subset _ ha⟩,A.red⟩

include h in
theorem SideBase.separate (A : C.SideBase S f e a d r) (hs : {S} ∈ F) : C.Separate r d :=
  fun _ hi hr hd => A.call.block_misses h hs A.edge A.red A.triangle hi hd A.triangle
    A.edge (by simp) (by simp) hr

theorem Giant.side (A : C.Giant S f e m a r i) (hf : IsFeasible (triangles G) F) :
    C.SideContact S f e a r :=
  ⟨A.second,(A.distinct hf).1.symm,A.triangle,⟨i,A.book,A.spoke⟩,.inl A.outer⟩

theorem SideContact.occupied (A : C.SideContact S f e a r) : a ∈ Tuza.occupied (F \ C.B) := by
  obtain ⟨i,hi,ha⟩ := A.partner
  exact support_subset_occupied (mem_filter.mp hi).1 ha

theorem SideContact.miss (A : C.SideContact S f e a r) (hf : IsFeasible (triangles G) F)
    (hs : {T} ∈ F) (hl : l ∈ T) : l ≠ a := by
  obtain ⟨i,hi,ha⟩ := A.partner
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  have hn : {T} ≠ i := by rintro rfl; simp at hc
  rintro rfl
  exact disjoint_left.mp (hf.disjoint hs (mem_sdiff.mp hi).1 hn) (by simpa using hl) ha

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t)
include J

theorem flip : C.PriorityJoin T S g f t :=
  ⟨J.right,J.left,J.second,J.first,J.outer,by rw [insert_comm]; exact J.contact⟩

theorem separate (hf : IsFeasible (triangles G) F) : Disjoint S T := by
  have hn : {S} ≠ ({T} : PageGroup _) := by
    intro hh
    exact C.tagged_partner_out hf J.left J.first J.contact (a := t) (.inl ⟨J.outer,rfl⟩)
      ((singleton_injective hh).symm ▸ J.second)
  simpa only [Function.onFun,support_singleton] using hf.disjoint J.left J.right hn

include h


theorem requests (A : C.SideContact S f e a r) (B : C.SideContact T g k b s)
    (hs : s ∉ extended G F) (hrt : r ≠ t) (hst : s ≠ t) (hrs : r ≠ s) (hab : a ≠ b) :
    C.MergedRequests {{S},{T}} {{f,g,t},{e,a,r},{k,b,s}} a b r := by
  have hf := h.feasible
  have hS := C.single_ordinary J.left
  have hT := C.single_ordinary J.right
  have hfo := IsFeasible.single_sub hS J.first
  have hgo := IsFeasible.single_sub hT J.second
  have heo := IsFeasible.single_sub hS A.edge
  have hko := IsFeasible.single_sub hT B.edge
  have hto := C.red_out hf (r := t) (.inl J.outer)
  have hro := C.red_out hf A.red
  have hso := C.red_out hf B.red
  have diff {x y} (hx : x ∈ S) (hy : y ∈ T) : x ≠ y :=
    fun hh => disjoint_left.mp (J.separate hf) hx (hh.symm ▸ hy)
  have clear {l m k a b r : Sym2 V}
      (hl : l ∈ occupied (F \ C.B)) (hm : m ∈ occupied (F \ C.B)) (hk : k ∉ occupied (F \ C.B))
      (ha : a ∈ occupied (F \ C.B)) (hb : b ∈ occupied (F \ C.B)) (hr : r ∉ occupied (F \ C.B))
      (hla : l ≠ a) (hlb : l ≠ b) (hma : m ≠ a) (hmb : m ≠ b) (hkr : k ≠ r) :
      Disjoint ({l,m,k} : Finset _) {a,b,r} := by
    simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton]
    grind only
  have d₁ := clear hfo hgo hto heo A.occupied hro A.other.symm (A.miss hf J.left J.first)
    (diff A.edge J.second).symm (A.miss hf J.right J.second) hrt.symm
  have d₂ := clear hfo hgo hto hko B.occupied hso (diff J.first B.edge)
    (B.miss hf J.left J.first) B.other.symm (B.miss hf J.right J.second) hst.symm
  have d₃ := clear heo A.occupied hro hko B.occupied hso (diff A.edge B.edge)
    (B.miss hf J.left A.edge) (A.miss hf J.right B.edge).symm hab hrs
  refine ⟨⟨insert_subset hS (singleton_subset_iff.mpr hT),by simp⟩,?_,?_,A.red,?_⟩
  · refine IsPacking.insert ?_ J.contact (by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact d₁
      · exact d₂)
    refine IsPacking.insert ?_ A.triangle (by
      intro u hu
      rw [mem_singleton.mp hu]
      exact d₃)
    exact (empty_packing _).insert B.triangle (by simp)
  · have neq {S U : Finset (Sym2 V)} (hs : S ∈ triangles G) (hd : Disjoint S U) :
        S ≠ U := by
      obtain ⟨p,hp⟩ := (triangles_triple G).ne hs
      exact fun hh => disjoint_left.mp hd hp (hh ▸ hp)
    have hne : {S} ≠ ({T} : PageGroup _) := fun hh =>
      diff J.first (singleton_injective hh ▸ J.first) rfl
    simp [score,books,hne,neq J.contact d₁,neq J.contact d₂,neq A.triangle d₃]
  · intro z hz hz'
    have hzt := ne_of_mem_of_not_mem hz' J.outer
    have hzs := ne_of_mem_of_not_mem hz' hs
    simp only [biUnion_insert,singleton_biUnion,id_eq,occupied,mem_insert,mem_singleton,
      mem_union,support_singleton] at hz ⊢
    have := J.first
    have := J.second
    have := A.edge
    have := B.edge
    grind only

end PriorityJoin
end Tuza.ColorPlan

