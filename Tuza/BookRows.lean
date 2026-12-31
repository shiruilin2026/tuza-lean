import Tuza.BookClass
import Tuza.FullLengths

/-! # Contacts with ordinary books at a regular single (§8.1)

On an oriented regular single xyz the unused edge is xy, and the
ordinary choice is xyd. The two demand rows are interchanged by swap.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z d u v t : V} {i j : PageGroup (Sym2 V)} {e f r k : Sym2 V}
    {T U : Finset (Sym2 V)} (h : IsOptimal (triangles G) F)

/-- A full spoke contact with the red edge still unspecified. -/
def SpokeContact (C : ColorPlan G F) (e : Sym2 V) (T : Finset (Sym2 V)) : Prop :=
  T ∈ triangles G ∧ ∃ f r, C.OrdinarySpoke f ∧ C.Red r ∧ T = {e,f,r}

/-- A full book contact uses a released base or an ordinary spoke. -/
def BookContact (C : ColorPlan G F) (e : Sym2 V) (T : Finset (Sym2 V)) : Prop :=
  T ∈ C.baseTriangles e ∨ C.SpokeContact e T

def BasicSpoke (C : ColorPlan G F) (e : Sym2 V) (T : Finset (Sym2 V)) : Prop :=
  T ∈ triangles G ∧ ∃ f r, C.OrdinarySpoke f ∧ r ∉ extended G F ∧ T = {e,f,r}

theorem BasicSpoke.spoke (A : C.BasicSpoke e T) : C.SpokeContact e T := by
  obtain ⟨ht,f,r,hf,hr,heq⟩ := A
  exact ⟨ht,f,r,hf,.inl hr,heq⟩

theorem BasicSpoke.basic (A : C.BasicSpoke e T) : T ∈ C.basicTriangles e := by
  obtain ⟨ht,f,r,hf,hr,heq⟩ := A
  exact C.mem_basicTriangles.mpr ⟨ht,f,hf.nonbase,r,hr,heq⟩

/-- This is exactly a full contact with its blue partner in an ordinary book. -/
theorem book_contact_iff (h : IsFeasible (triangles G) F) :
    C.BookContact e T ↔ T ∈ triangles G ∧ ∃ f ∈ C.blue, ∃ r, C.Red r ∧
      T = {e,f,r} ∧ ∃ i ∈ books (F \ C.B), f ∈ support i := by
  constructor
  · rintro (hT|⟨ht,f,r,hf,hr,heq⟩)
    · obtain ⟨ht,f,_,r,⟨i,hi,hfi,_⟩,hr,heq⟩ := C.mem_baseTriangles.mp hT
      exact ⟨ht,f,C.released_blue h hi (fixed_subset _ hfi),r,hr,heq,i,C.ordinary hi,
        fixed_subset _ hfi⟩
    obtain ⟨i,hi,hfi,_⟩ := id hf
    exact ⟨ht,f,C.nonbase_blue hf.nonbase,r,hr,heq,i,hi,hfi⟩
  · rintro ⟨ht,f,hf,r,hr,heq,i,hi,hfi⟩
    by_cases hc : f ∈ core (F \ C.B)
    · obtain ⟨j,hj,hfj⟩ := mem_biUnion.mp hc
      have he := h.owner (mem_sdiff.mp hj).1 (mem_sdiff.mp (mem_filter.mp hi).1).1
        (fixed_subset _ hfj) hfi
      subst j
      have hrel := C.released_base hi hf hfj
      obtain ⟨d,hd,_⟩ := C.input _ hrel
      exact .inl (C.mem_baseTriangles.mpr ⟨ht,f,d,r,⟨i,hrel,hfj,hd⟩,hr,heq⟩)
    exact .inr ⟨ht,f,r,⟨i,hi,hfi,hc⟩,hr,heq⟩

/-- The ordinary choice pins down which endpoint of xz is incident
to the spoke. The full red edge is then zu. -/
structure SpokeAt (C : ColorPlan G F) (x z u : V) : Prop where
  triangle : tri x z u ∈ triangles G
  spoke : C.OrdinarySpoke s(x, u)
  red : C.Red s(z, u)

theorem SpokeAt.contact (A : C.SpokeAt x z u) : C.SpokeContact s(x, z) (tri x z u) :=
  ⟨A.triangle,_,_,A.spoke,A.red,book_sides _ _ _⟩

theorem SpokeAt.basic (A : C.SpokeAt x z u) (he : s(z, u) ∉ extended G F) :
    C.BasicSpoke s(x, z) (tri x z u) :=
  ⟨A.triangle,_,_,A.spoke,he,book_sides _ _ _⟩

theorem SpokeAt.opp (A : C.SpokeAt x z u) (B : C.SpokeAt y z v)
    (hs : {tri x y z} ∈ F) (R : C.OrdinaryChoice x y d i j)
    {k l : Sym2 V} (hk : C.Tag s(z, u) k) (hl : C.Tag s(z, v) l)
    (h : IsOptimal (triangles G) F) : k = l :=
  C.opposite_classes h hs R (by rw [← book_sides]; exact A.triangle)
    (by rw [← book_sides]; exact B.triangle) A.spoke hk hl B.spoke

structure BookRows (C : ColorPlan G F) (x y z d : V) (i j : PageGroup (Sym2 V)) : Prop where
  single : {tri x y z} ∈ F
  choice : C.OrdinaryChoice x y d i j
  clear : ∀ k, ¬ C.LooseKey s(x, y) k
  left : Two (C.LooseKey s(x, z))
  right : Two (C.LooseKey s(y, z))

namespace BookRows
variable (L : C.BookRows x y z d i j)
include L

theorem swap : C.BookRows y x z d j i :=
  ⟨by rw [tri_swap]; exact L.single,L.choice.swap,by rw [Sym2.eq_swap]; exact L.clear,
    L.right,L.left⟩

theorem at_choice {a : V} {p q : PageGroup (Sym2 V)} (A : C.OrdinaryChoice x y a p q) :
    C.BookRows x y z a p q := ⟨L.single,A,L.clear,L.left,L.right⟩

include h

theorem position (ht : {s(x, z),f,r} ∈ triangles G) (hf : C.OrdinarySpoke f)
    (hr : C.Red r) :
    ∃ t, f = s(x, t) ∧ r = s(z, t) ∧ C.SpokeAt x z t := by
  obtain ⟨k,hk⟩ := C.tag_of_red hr
  obtain ⟨a,b,t,heq,rfl,rfl,hform⟩ := named_contact ht rfl
  have hx := (C.opposite_spoke h L.single L.choice ht hf hk L.right (L.clear _)).1
  have htri : tri a b t ∈ triangles G := hform ▸ ht
  have hne := tri_distinct htri
  rw [Sym2.mem_iff] at hx
  rw [Sym2.eq_iff] at heq
  have he : x = a ∧ z = b := by grind only
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨t,rfl,rfl,htri,hf,hr⟩

theorem spoke_iff : C.SpokeContact s(x, z) T ↔ ∃ t, T = tri x z t ∧ C.SpokeAt x z t := by
  constructor
  · rintro ⟨ht,f,r,hf,hr,rfl⟩
    obtain ⟨t,rfl,rfl,A⟩ := L.position h ht hf hr
    exact ⟨t,(book_sides _ _ _).symm,A⟩
  · rintro ⟨_,rfl,A⟩
    exact A.contact

theorem basic_iff : C.BasicSpoke s(x, z) T ↔
    ∃ t, T = tri x z t ∧ C.SpokeAt x z t ∧ s(z, t) ∉ extended G F := by
  constructor
  · rintro ⟨ht,f,r,hf,hr,rfl⟩
    obtain ⟨t,rfl,rfl,A⟩ := L.position h ht hf (.inl hr)
    exact ⟨t,(book_sides _ _ _).symm,A,hr⟩
  · rintro ⟨_,rfl,A,hr⟩
    exact A.basic hr

theorem location (A : C.SpokeAt x z t) :
    s(x, t) ∈ support i ∧ (t = d ∨ Opposed (F \ C.B) s(x, d) s(x, t)) := by
  obtain ⟨k,hk⟩ := C.tag_of_red A.red
  have ht := A.triangle
  rw [book_sides] at ht
  obtain ⟨_,hfi,hpos⟩ :=
    C.opposite_spoke h L.single L.choice ht A.spoke hk L.right (L.clear _)
  refine ⟨hfi,?_⟩
  rcases hpos with heq|hall
  · left
    rw [Sym2.eq_iff] at heq
    grind only
  exact .inr (Opposed.symm ⟨i,(mem_filter.mp L.choice.left).1,hfi,L.choice.first,hall⟩)

theorem other_unique (A : C.SpokeAt x z u) (B : C.SpokeAt x z v) (hu : u ≠ d)
    (hv : v ≠ d) : u = v := by
  obtain ⟨_,_,_,h₁⟩ := A.spoke
  obtain ⟨_,_,_,h₂⟩ := B.spoke
  exact (h.feasible.mono sdiff_subset).opposed_unique
    ((L.location h A).2.resolve_left hu) ((L.location h B).2.resolve_left hv)
    L.choice.first_spoke h₁ h₂ (tri_distinct A.triangle).2.2.symm
    (tri_distinct B.triangle).2.2.symm

theorem also_right (A : C.SpokeAt x z d) : C.SpokeAt y z d := by
  have hyz : G.Adj y z := triangle_subset_edges G (e := s(y, z))
    ((h.feasible.valid _ L.single).subset (mem_singleton_self _)) (by simp [tri])
  have hzd : G.Adj z d := triangle_subset_edges G (e := s(z, d)) A.triangle (by simp [tri])
  have hyd : G.Adj y d := triangle_subset_edges G (e := s(y, d)) L.choice.triangle (by simp [tri])
  exact ⟨triangle_mem G hyz hzd hyd.symm,
    ⟨_,L.choice.right,L.choice.second,L.choice.second_spoke⟩,A.red⟩

theorem two_imply_right (A : C.SpokeAt x z u) (B : C.SpokeAt x z v) (hne : u ≠ v) :
    C.SpokeAt y z d := by
  by_cases hu : u = d
  · exact L.also_right h (hu ▸ A)
  have hv : v = d := by_contra fun hv => hne (L.other_unique h A B hu hv)
  exact L.also_right h (hv ▸ B)

end BookRows

include h in
theorem Regular.book_rows (A : C.Regular (tri x y z) s(x, y) T)
    (R : C.OrdinaryChoice x y d i j) : C.BookRows x y z d i j := by
  have hd := tri_distinct ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
  refine ⟨A.single,R,A.clear,A.lists _ (tip_edge _ _ _) ?_,A.lists _ (by simp [tri]) ?_⟩ <;>
    simp only [ne_eq,Sym2.eq_iff] <;> grind only

end Tuza.ColorPlan
