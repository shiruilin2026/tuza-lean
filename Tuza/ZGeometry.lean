import Tuza.YProtection
import Tuza.RequestPair

/-! # Geometry of the remaining two-single fans Z (§§14, 19) -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


def FacesY (C : ColorPlan G F) (f : Sym2 V) :=
  ∃ o x y u i j, C.SpokeFan o x y u i j ∧ i ≠ j ∧ f = s(x,y)

structure ClassZ (C : ColorPlan G F) (o x y u : V) : Prop extends C.UniqueFan o x y u where
  left : InSingle F s(x,u)
  right : InSingle F s(y,u)

include h hinj in
theorem UniqueFan.remaining (A : C.UniqueFan o x y u) :
    (∃ i j, C.SpokeFan o x y u i j ∧ i ≠ j) ∨ C.ClassZ o x y u :=
  (A.cases_YZ h hinj).imp_right fun B => ⟨A,B.1,B.2⟩

namespace ClassZ
variable (A : C.ClassZ o x y u)
include A

theorem flip : C.ClassZ o y x u := ⟨A.toUniqueFan.flip,A.right,A.left⟩

omit A [Fintype V] in
theorem sides (he : e ∈ tri o x y) (hne : e ≠ s(x,y)) :
    e = s(o,x) ∨ e = s(o,y) := by
  rw [tri,mem_insert,mem_insert,mem_singleton,eq_swap (a := y) (b := o)] at he
  exact he.imp_right fun hh => hh.resolve_left hne

include h

theorem primary : C.Primary s(o,x) s(x,u) s(o,u) := by
  have hx := (A.lengths.first_tip u).mpr rfl
  have hy := (A.lengths.second_tip u).mpr rfl
  obtain ⟨p,B⟩ := (C.fan_basic_keys h A.single hx hy).1.primary
  obtain ⟨rfl,_⟩ := B.label A.lengths.first
  exact B

theorem request (ht : {T} ∈ F) (hp : s(x,u) ∈ T) :
    C.PriorityJoin (tri o x y) T s(o,x) s(x,u) s(o,u) :=
  ⟨A.single,ht,by simp [tri],hp,(A.primary h).outer,(A.primary h).triangle⟩

theorem requests :
    ∃ T U, C.PriorityJoin (tri o x y) T s(o,x) s(x,u) s(o,u) ∧
      C.PriorityJoin (tri o x y) U s(o,y) s(y,u) s(o,u) ∧ T ≠ U := by
  obtain ⟨T,hT,hx⟩ := A.left
  obtain ⟨U,hU,hy⟩ := A.right
  have J := A.request h hT hx
  refine ⟨T,U,J,?_,?_⟩
  · rw [tri_swap_last]; exact A.flip.request h hU hy
  rintro rfl
  have hxy := tri_distinct ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
  exact disjoint_left.mp (J.separate h.feasible) (by simp [tri] : s(x,y) ∈ _)
    (triangle_ends ((h.feasible.valid _ hT).subset (mem_singleton_self _)) hx hy
      (by simp) (by simp) hxy.2.1)

theorem distinct :
    ({s(o,x),s(x,u),s(o,u)} : Finset _) ≠ {s(o,y),s(y,u),s(o,u)} := by
  have hn := tri_distinct ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
  exact (A.primary h).red_diff h (A.flip.primary h) A.single (by simp [tri])
    (tip_edge _ _ _) (by rw [ne_eq,Sym2.eq_iff]; grind only)

theorem left_unique (J : C.PriorityJoin (tri o x y) T s(o,x) f t) :
    f = s(x,u) ∧ t = s(o,u) := by
  have B : C.Primary s(o,x) f t := ⟨J.contact,
    C.single_nonbase h.feasible J.right J.second,J.outer⟩
  have he := (short_unique A.lengths.first B.basic).trans (tri_edges _ _ _)
  have hm : t ∈ ({s(o,x),s(x,u),s(o,u)} : Finset _) := by rw [← he]; simp
  rw [mem_insert,mem_insert,mem_singleton] at hm
  have h₀ := ne_of_mem_of_not_mem (mem_union_left (supplement G F)
    (IsFeasible.single_sub A.single J.first)) J.outer
  have h₁ := ne_of_mem_of_not_mem (mem_union_left (supplement G F)
    (in_old_support (mem_sdiff.mp (A.primary h).partner).1)) J.outer
  obtain rfl := (hm.resolve_left h₀.symm).resolve_left h₁.symm
  exact ⟨partner_of_same_red J.contact (A.primary h).triangle,rfl⟩

theorem short_red (J : C.PriorityJoin (tri o x y) T e f t) (he : e ≠ s(x,y)) : t = s(o,u) := by
  rcases sides J.first he with rfl|rfl
  · exact (A.left_unique h J).2
  rw [tri_swap_last] at J
  exact (A.flip.left_unique h J).2

/-- Uniqueness of the paired red already forbids a Z-to-Z short request. -/
theorem no_Z {o' x' y' u'} (B : C.ClassZ o' x' y' u')
    (J : C.PriorityJoin (tri o x y) (tri o' x' y') e f t)
    (he : e ≠ s(x,y)) (hf : f ≠ s(x',y')) : False :=
  (J.common h.feasible).ne (A.unique B.single B.lengths
    ((A.short_red h J he).symm.trans (B.short_red h J.flip hf)))

theorem not_Y : ¬C.FacesY s(x,u) := by
  rintro ⟨b,d,z,v,i,j,W,hij,he⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact A.toUniqueFan.no_Y h A.left A.right W hij
  exact A.toUniqueFan.no_Y h A.left A.right W.flip hij.symm

include hinj

theorem left_needed (J : C.PriorityJoin (tri o x y) T s(o,x) f t) :
    t = s(o,u) ∧ ¬C.FacesY f ∧ ¬C.Dispensable T {s(o,x),f,t} := by
  obtain ⟨rfl,rfl⟩ := A.left_unique h J
  obtain ⟨b,d,z,_,_,_,rfl⟩ := (mem_triangles G).mp
    ((h.feasible.valid _ J.right).subset (mem_singleton_self _))
  obtain ⟨w,hw⟩ := page_form J.second
  refine ⟨rfl,A.not_Y h,?_⟩
  rw [← tri_edges,hw]
  exact A.toUniqueFan.needed h hinj A.right (hw ▸ J.right)

theorem opposite (J : C.PriorityJoin (tri o x y) T e f t) (he : e ≠ s(x,y)) :
    t = s(o,u) ∧ ¬C.FacesY f ∧ ¬C.Dispensable T {e,f,t} := by
  rcases sides J.first he with rfl|rfl
  · exact A.left_needed h hinj J
  rw [tri_swap_last] at J
  exact A.flip.left_needed h hinj J

end ClassZ
end
end Tuza.ColorPlan
