import Tuza.RegularOmissions
import Tuza.GuardContact
import Tuza.DominateSelect

/-! # Common contacts and degrees at regular singles (§§8,12)

A common full contact has exactly one demand at each single. If the
first single has an ordinary choice no second common contact is
possible, regardless of the list lengths at the other single.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R U : Finset (Sym2 V)} {a b r e f t m k l : Sym2 V}

structure CommonContact (C : ColorPlan G F) (S T : Finset (Sym2 V)) (e f r : Sym2 V) : Prop where
  first : {S} ∈ F
  second : {T} ∈ F
  ne : S ≠ T
  left : e ∈ S
  right : f ∈ T
  red : C.Red r
  triad : {e,f,r} ∈ triangles G

namespace CommonContact
variable (A : C.CommonContact S T a b r)
include A

theorem swap : C.CommonContact T S b a r :=
  ⟨A.second,A.first,A.ne.symm,A.right,A.left,A.red,by rw [insert_comm]; exact A.triad⟩

theorem separate (h : IsFeasible (triangles G) F) : Disjoint S T := by
  simpa using (show Disjoint (support {S}) (support {T}) from h.disjoint A.first A.second (by simpa using A.ne))

theorem contact (h : IsFeasible (triangles G) F) : C.Contact {a,b,r} :=
  ⟨r,by simp,A.red,a,C.single_edge_blue h A.first A.left,b,
    C.single_edge_blue h A.second A.right,rfl,{S},C.single_ordinary A.first,
    {T},C.single_ordinary A.second,by simpa using A.ne,by simpa using A.left,by simpa using A.right⟩

theorem guard (L : C.Regular S m R) (hr : C.Tag r k) : C.GuardAt S T m R a b r k :=
  ⟨L,A.second,A.ne,A.left,A.right,A.triad,hr⟩

theorem demand (h : IsFeasible (triangles G) F) (L : C.Regular S m R) : a ≠ m := by
  obtain ⟨_,hr⟩ := C.tag_of_red A.red
  exact (A.guard L hr).demand h

theorem tag_eq (h : IsOptimal (triangles G) F) (L : C.Regular S m R)
    (B : C.CommonContact S T e f t) (hr : C.Tag r k) (ht : C.Tag t l) : k = l := by
  by_contra hkl
  by_cases he : e = a
  · subst e
    by_cases hf : b = f
    · subst f
      have heq := partner_of_same_red
        (show {a,r,b} ∈ triangles G by rw [pair_comm r b]; exact A.triad)
        (show {a,t,b} ∈ triangles G by rw [pair_comm t b]; exact B.triad)
      exact (C.tag_separation h.feasible hr ht hkl).1 heq
    obtain ⟨_,_,_,_,_,hd,_⟩ := C.expose_opposite h A.second A.right B.right hf
      A.swap.triad B.swap.triad (C.single_nonbase h.feasible A.first A.left)
      (C.single_nonbase h.feasible B.first B.left) hr ht hkl
    exact disjoint_left.mp hd (by simp : a ∈ _) (by simp)
  exact (A.guard L hr).witness_external h B.left he (B.demand h.feasible L)
    ⟨C.single_nonbase h.feasible B.second B.right,ht,B.triad⟩ hkl B.right

/-- The uniqueness assertion at the start of Section 8. -/
theorem unique (h : IsOptimal (triangles G) F) (L : C.Regular S m R)
    (B : C.CommonContact S T e f t) : a = e ∧ b = f ∧ r = t := by
  obtain ⟨k,hr⟩ := C.tag_of_red A.red
  obtain ⟨l,ht⟩ := C.tag_of_red B.red
  obtain rfl := A.tag_eq h L B hr ht
  obtain ⟨u,v,w,rfl,rfl,rfl,_⟩ := named_contact A.triad rfl
  obtain ⟨p,q,z,rfl,rfl,rfl,_⟩ := named_contact B.triad rfl
  have hu : u = p := by
    by_contra hn
    exact disjoint_left.mp (A.separate h.feasible)
      (triangle_ends ((h.feasible.valid _ A.first).subset (mem_singleton_self _))
        A.left B.left (by simp) (by simp) hn)
      (triangle_ends ((h.feasible.valid _ A.second).subset (mem_singleton_self _))
        A.right B.right (by simp) (by simp) hn)
  have hv : v = q := C.tag_same_vertex h.feasible A.first A.left B.left hr ht
    (by simp) (by simp) (by simp) (by simp)
  have hw : w = z := C.tag_same_vertex h.feasible A.second A.right B.right hr ht
    (by simp) (by simp) (by simp) (by simp)
  simp [hu,hv,hw]

theorem incompatible (h : IsOptimal (triangles G) F) (L : C.Regular S m R)
    {n : Sym2 V} (M : C.Regular T n U) : ¬ C.Compatible m n R U := by
  intro hc
  rcases C.independent h L M A.ne hc A.triad (A.contact h.feasible) with hd|hd
  · exact disjoint_left.mp hd (by simp) A.left
  exact disjoint_left.mp hd (by simp) A.right

end CommonContact

namespace RegularIndex
noncomputable section
variable (X : C.RegularIndex)

def neighbors (s : X.sites) : Finset X.sites :=
  univ.filter fun t => ∃ e f r, C.CommonContact (X.single s) (X.single t) e f r

def through (s : X.sites) (e : Sym2 V) : Finset X.sites :=
  univ.filter fun t => ∃ f r, C.CommonContact (X.single s) (X.single t) e f r

theorem mem_neighbors {s t : X.sites} :
    t ∈ X.neighbors s ↔ ∃ e f r, C.CommonContact (X.single s) (X.single t) e f r := by
  simp [neighbors]

theorem mem_through {s t : X.sites} :
    t ∈ X.through s e ↔ ∃ f r, C.CommonContact (X.single s) (X.single t) e f r := by
  simp [through]

theorem irreflexive (s : X.sites) : s ∉ X.neighbors s := by
  intro hm
  obtain ⟨_,_,_,A⟩ := X.mem_neighbors.mp hm
  exact A.ne rfl

theorem through_sub (s : X.sites) (e : Sym2 V) : X.through s e ⊆ X.neighbors s := by
  intro t ht
  exact X.mem_neighbors.mpr ⟨e,X.mem_through.mp ht⟩

theorem disjoint_through (s : X.sites) (h : IsOptimal (triangles G) F)
    (L : C.Regular (X.single s) (X.edge s) R) (hne : e ≠ f) :
    Disjoint (X.through s e) (X.through s f) := by
  refine disjoint_left.mpr fun t ht hu => ?_
  obtain ⟨_,_,A⟩ := X.mem_through.mp ht
  obtain ⟨_,_,B⟩ := X.mem_through.mp hu
  exact hne (A.unique h L B).1

def degree (s : X.sites) (e : Sym2 V) (z : X.sites → Bool) :=
  ((X.through s e).filter fun t => z t).card

theorem degree_add (s : X.sites) (h : IsOptimal (triangles G) F)
    (L : C.Regular (X.single s) (X.edge s) R) (hne : e ≠ f)
    (he : X.single s = {X.edge s,e,f}) (z : X.sites → Bool) :
    X.degree s e z + X.degree s f z = ((X.neighbors s).filter fun t => z t).card := by
  have hu : X.neighbors s = X.through s e ∪ X.through s f := by
    refine Subset.antisymm ?_ (union_subset (X.through_sub _ _) (X.through_sub _ _))
    intro t ht
    obtain ⟨a,b,r,A⟩ := X.mem_neighbors.mp ht
    have hm := A.left
    rw [he,mem_insert,mem_insert,mem_singleton] at hm
    rcases hm.resolve_left (A.demand h.feasible L) with rfl|rfl
    · exact mem_union_left _ (X.mem_through.mpr ⟨_,_,A⟩)
    exact mem_union_right _ (X.mem_through.mpr ⟨_,_,A⟩)
  rw [hu,filter_union,card_union_of_disjoint
    ((X.disjoint_through s h L hne).mono (filter_subset _ _) (filter_subset _ _))]
  rfl

end
end RegularIndex
end Tuza.ColorPlan
