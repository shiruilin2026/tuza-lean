import Tuza.RetainedRows
import Tuza.FanBound

/-! # The two additional priority sets (§9.2)

The predicates retain the local list conditions used for exclusions.
The cardinality bridges count contacts rather than book presentations.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    {u v w x y c : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

def ExteriorOption (C : ColorPlan G F) (e r : Sym2 V) : Prop :=
  r ∉ extended G F ∧ C.BaseKey e r

structure PriorityBC (C : ColorPlan G F) (S : Finset (Sym2 V)) (f : Sym2 V) : Prop where
  empty : C.NoBasicOff S f
  options : ∃ e ∈ S, e ≠ f ∧ Two (C.ExteriorOption e)

structure PriorityL (C : ColorPlan G F) (S : Finset (Sym2 V)) (f e r : Sym2 V) : Prop where
  empty : C.NoBasicOff S f
  side : e ∈ S
  diff : e ≠ f
  options : Three (C.BaseKey e)
  outer : C.ExteriorOption e r
  unique : ∀ k, C.ExteriorOption e k → k = r

structure PriorityP (C : ColorPlan G F) (S : Finset (Sym2 V)) (f : Sym2 V) : Prop where
  empty : C.NoBasicOff S f
  options : ∃ e ∈ S, ∃ m ∈ S, e ≠ f ∧ m ≠ f ∧ e ≠ m ∧
    ∃ r, C.ExteriorOption e r ∧ C.ExteriorOption m r

theorem ExteriorOption.side (A : C.ExteriorOption e r) (he : e ∈ S) (hne : e ≠ f) :
    ∃ a d, C.SideBase S f e a d r := by
  obtain ⟨hr,b,d,s,hc,hk,hs,ht⟩ := A
  obtain rfl := C.exterior_tag hk hr
  exact ⟨b,d,he,hne,ht,hc,hs⟩

theorem PriorityL.two (A : C.PriorityL S f e r) : Two (C.BaseKey e) := by
  obtain ⟨k,l,_,hk,hl,_,hne,_⟩ := A.options
  exact ⟨k,l,hk,hl,hne⟩

theorem PriorityL.priority (A : C.PriorityL S f e r) : C.FanPriority S f :=
  .double A.side A.diff A.two

theorem PriorityP.priority (A : C.PriorityP S f) : C.FanPriority S f := by
  obtain ⟨_,he,_,hm,hef,hmf,hem,_,h₁,h₂⟩ := A.options
  exact .both he hm hef hmf hem h₁.2 h₂.2

include h in
theorem PriorityL.single_partner (A : C.PriorityL S f e r) (hs : {S} ∈ F) (hf : f ∈ S)
    (ht : T ∈ C.basicTriangles f) : SinglePartner F S T := by
  obtain ⟨ht,g,hg,t,hout,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨_,hk,hn⟩ := A.two.avoid t
  obtain ⟨P,hP,hne,hgp⟩ := C.base_loose_single h hs A.side hf A.diff hk hg
    (a := t) (.inl ⟨hout,rfl⟩) ht hn.symm
  exact ⟨P,hP,hne,not_disjoint_iff.mpr ⟨_,by simp,hgp⟩⟩

include h in
theorem PriorityP.single_partner (A : C.PriorityP S f) (hs : {S} ∈ F) (hf : f ∈ S)
    (ht : T ∈ C.basicTriangles f) : SinglePartner F S T := by
  obtain ⟨e,he,m,hm,hef,hmf,hem,r,h₁,h₂⟩ := A.options
  obtain ⟨ht,g,hg,t,hout,rfl⟩ := C.mem_basicTriangles.mp ht
  have htr : t ≠ r := by
    rintro rfl
    exact C.exterior_pair h hs hf he hm hef.symm hmf.symm hem
      (show C.BasicKey f t from ⟨hout,g,hg,ht⟩).any (.inr h₁.2) (.inr h₂.2) hout
  obtain ⟨P,hP,hne,hgp⟩ := C.base_loose_single h hs he hf hef h₁.2 hg
    (a := t) (.inl ⟨hout,rfl⟩) ht htr
  exact ⟨P,hP,hne,not_disjoint_iff.mpr ⟨_,by simp,hgp⟩⟩

theorem PriorityP.both (A : C.PriorityP (tri u v x) s(u, v)) :
    ∃ r, C.ExteriorOption s(u, x) r ∧ C.ExteriorOption s(v, x) r := by
  obtain ⟨e,he,m,hm,hef,hmf,hem,r,h₁,h₂⟩ := A.options
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he hm
  rcases he.resolve_left hef with rfl|rfl <;> rcases hm.resolve_left hmf with rfl|rfl
  · exact False.elim (hem rfl)
  · exact ⟨r,h₁,h₂⟩
  · exact ⟨r,h₂,h₁⟩
  exact False.elim (hem rfl)

theorem SideBase.tip_form (A : C.SideBase S f s(u, x) a d s(x, c)) (huc : u ≠ c) :
    a = s(u, c) := by
  have ht := A.triangle
  have hu := triangle_ends ht (by simp : s(u, x) ∈ _) (by simp : s(x, c) ∈ _)
    (by simp : u ∈ _) (by simp : c ∈ _) huc
  have hn := tri_distinct (show tri u x c ∈ triangles G from
    triangle_mem G (triangle_subset_edges G ht (by simp : s(u, x) ∈ _))
      (triangle_subset_edges G ht (by simp : s(x, c) ∈ _))
      (show G.Adj u c from triangle_subset_edges G ht hu).symm)
  rw [mem_insert,mem_insert,mem_singleton] at hu
  rcases hu with hh|hh|hh
  · rw [Sym2.eq_iff] at hh; grind only
  · exact hh.symm
  · rw [Sym2.eq_iff] at hh; grind only

/-- In coordinates, the two options share their tip c, red xc and
base endpoint c. -/
theorem PriorityP.shape (A : C.PriorityP (tri u v x) s(u, v))
    (hf : IsFeasible (triangles G) F) (hs : {tri u v x} ∈ F) :
    ∃ c d l, s(x, c) ∉ extended G F ∧
      C.SideBase (tri u v x) s(u, v) s(u, x) s(u, c) d s(x, c) ∧
      C.SideBase (tri u v x) s(u, v) s(v, x) s(v, c) l s(x, c) := by
  obtain ⟨r,h₁,h₂⟩ := A.both
  have hd := tri_distinct ((hf.valid _ hs).subset (mem_singleton_self _))
  have hu := tip_edge u v x
  have hv : s(v, x) ∈ tri u v x := by simp [tri]
  obtain ⟨p,hp,hu',hall⟩ := C.exterior_vertex hf hs hu (.inr h₁.2) h₁.1
  have hv' := hall _ hv (.inr h₂.2)
  rw [Sym2.mem_iff] at hu' hv'
  have hpx : p = x := by grind only
  subst p
  obtain ⟨c,rfl⟩ := mk_from_mem hp
  obtain ⟨a,d,B⟩ := h₁.side (f := s(u, v)) hu (by rw [ne_eq,Sym2.eq_iff]; grind only)
  obtain ⟨b,l,D⟩ := h₂.side (f := s(u, v)) hv (by rw [ne_eq,Sym2.eq_iff]; grind only)
  have huc : u ≠ c := fun hh => (B.contact.out hf hs).2 (by rw [← hh,Sym2.eq_swap]; exact hu)
  have hvc : v ≠ c := fun hh => (D.contact.out hf hs).2 (by rw [← hh,Sym2.eq_swap]; exact hv)
  obtain rfl := B.tip_form huc
  obtain rfl := D.tip_form hvc
  exact ⟨c,d,l,h₁.1,B,D⟩

end Tuza.ColorPlan
