import Tuza.Independent

/-! # The red class of contacts with books (Lemma 6.5)

Opposite base contacts are excluded already by the two loose classes
at each demand and the rigidity of an ordinary choice. The remaining
cases are opposite spokes and a base facing a spoke.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S R T U : Finset (Sym2 V)} {m e e' k l : Sym2 V}
    {x y z d : V} {i j : PageGroup (Sym2 V)}

/-- Book partners include released bases and ordinary spokes. For
spokes the argument also allows an unmarked edge of a block. -/
def BookKey (C : ColorPlan G F) (e k : Sym2 V) : Prop :=
  C.BaseKey e k ∨ ∃ f r, C.OrdinarySpoke f ∧ C.Tag r k ∧ {e,f,r} ∈ triangles G

theorem Incidence.book_key (A : C.Incidence S T e k)
    (h : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (hn : ¬ SinglePartner F S T) : C.BookKey e k := by
  obtain ⟨ht,_,he,_,f,hf,r,hr,htag,rfl⟩ := A
  by_cases hc : f ∈ core (F \ C.B)
  · obtain ⟨a,ha,hfa⟩ := mem_biUnion.mp hc
    have haf := (mem_sdiff.mp ha).1
    rcases h.valid _ haf with ⟨P,_,rfl⟩|⟨P,_,Q,_,hpq,_,rfl⟩
    · rw [fixed_single] at hfa
      exact False.elim (hn ⟨P,haf,fun heq => C.tagged_partner_out h hs he ht htag (heq ▸ hfa),
        not_disjoint_iff.mpr ⟨f,by simp,hfa⟩⟩)
    have hb : ({P,Q} : PageGroup _) ∈ books (F \ C.B) := mem_filter.mpr ⟨ha,card_pair hpq⟩
    have hrel := C.released_base hb hf hfa
    obtain ⟨a,ha,_⟩ := C.input _ hrel
    exact .inl ⟨f,a,r,⟨_,hrel,hfa,ha⟩,htag,hr,ht⟩
  obtain ⟨a,ha,hfa⟩ := mem_biUnion.mp (mem_sdiff.mp hf).1
  have haf := (mem_sdiff.mp ha).1
  rcases h.valid _ haf with ⟨P,_,rfl⟩|⟨P,_,Q,_,hpq,_,rfl⟩
  · exact False.elim (hc (mem_biUnion.mpr ⟨_,ha,by simpa using hfa⟩))
  exact .inr ⟨f,r,⟨_,mem_filter.mpr ⟨ha,card_pair hpq⟩,hfa,hc⟩,htag,ht⟩

/-- Two book keys at the named demands agree. -/
theorem book_keys (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (hs : {tri x y z} ∈ F) (A : C.OrdinaryChoice x y d i j)
    (hx : Two (C.LooseKey s(x,z))) (hy : Two (C.LooseKey s(y,z)))
    (hk : C.BookKey s(x,z) k) (hl : C.BookKey s(y,z) l) : k = l := by
  have hxz := tip_edge x y z
  have hyz : s(y,z) ∈ tri x y z := by simp [tri]
  have hxy := (tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))).1
  have hne : s(x,z) ≠ s(y,z) := by simp only [Ne,Sym2.eq_iff]; grind only
  rcases hk with hk|⟨f,r,hf,hr,hT⟩ <;> rcases hl with hl|⟨g,t,hg,ht,hU⟩
  · obtain ⟨a,ha,hak⟩ := hy.avoid k
    obtain ⟨b,hb,hbl⟩ := hx.avoid l
    exact False.elim (C.symmetric_loose h hs A ha hb hk hl hak hbl)
  · obtain ⟨f,_,r,hcall,hr,hred,hT⟩ := hk
    exact C.base_spoke_class h hs hxz hyz hne hT hU rfl rfl hcall hred hr ht
      (mem_sdiff.mp hg.nonbase).1 (by obtain ⟨_,_,_,hn⟩ := hg; exact hn)
  · obtain ⟨g,_,t,hcall,ht,hred,hU⟩ := hl
    exact (C.base_spoke_class h hs hyz hxz hne.symm hU hT rfl rfl hcall hred ht hr
      (mem_sdiff.mp hf.nonbase).1 (by obtain ⟨_,_,_,hn⟩ := hf; exact hn)).symm
  exact C.opposite_classes h hs A hT hU hf hr ht hg

/-- The two demands may be presented in either order. -/
theorem Regular.book_keys (L : C.Regular S m R) (h : IsOptimal (triangles G) F)
    (he : e ∈ S) (he' : e' ∈ S) (hem : e ≠ m) (he'm : e' ≠ m) (hne : e ≠ e')
    (hk : C.BookKey e k) (hl : C.BookKey e' l) : k = l := by
  have hx := L.lists e he hem
  have hy := L.lists e' he' he'm
  have hs := L.single
  obtain ⟨x,y,d,i,j,rfl,_,A⟩ := L.choice
  obtain ⟨a,b,c,_,_,_,rfl⟩ := (mem_triangles G).mp
    ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  obtain ⟨z,hs'⟩ := page_form L.unused
  rw [hs'] at hs
  simp only [hs',book_sides,mem_insert,mem_singleton] at he he'
  rcases he.resolve_left hem with rfl|rfl <;> rcases he'.resolve_left he'm with rfl|rfl
  · exact False.elim (hne rfl)
  · exact C.book_keys h hs A hx hy hk hl
  · exact (C.book_keys h hs A hy hx hl hk).symm
  exact False.elim (hne rfl)

/-- Lemma 6.5, for full contacts without a single partner. -/
theorem bookclass (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (L : C.Regular S m R) (A : C.Incidence S T e k) (B : C.Incidence S U e' l)
    (hem : e ≠ m) (he'm : e' ≠ m) (hne : e ≠ e')
    (ht : ¬ SinglePartner F S T) (hu : ¬ SinglePartner F S U) : k = l :=
  L.book_keys h A.2.2.1 B.2.2.1 hem he'm hne (A.book_key h.feasible L.single ht)
    (B.book_key h.feasible L.single hu)

theorem bookclass_of_lists (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (hs : {tri x y z} ∈ F) (Q : C.OrdinaryChoice x y d i j)
    (hl : C.UnusedLists s(x,z) s(y,z) s(x,y))
    (A : C.Incidence (tri x y z) T e k) (B : C.Incidence (tri x y z) U e' l)
    (hne : e ≠ e') (ht : ¬ SinglePartner F (tri x y z) T)
    (hu : ¬ SinglePartner F (tri x y z) U) : k = l := by
  obtain ⟨hxy,hyz,hzx⟩ := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have hn := C.unused h hinj hs (tip_edge _ _ _) (by simp [tri]) (by simp [tri])
    (by simp only [Ne,Sym2.eq_iff]; grind only) (by simp only [Ne,Sym2.eq_iff]; grind only)
    (by simp only [Ne,Sym2.eq_iff]; grind only) hl
  exact C.bookclass h (C.regular_of_lists h hinj hs Q hl) A B
    (fun he => hn ⟨k,he ▸ C.incidence_any A⟩) (fun he => hn ⟨l,he ▸ C.incidence_any B⟩)
    hne ht hu

theorem bookclass_of_strong (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (hs : {tri x y z} ∈ F) (Q : C.OrdinaryChoice x y d i j)
    (hl : C.StrongBounds s(x,z) s(y,z) s(x,y))
    (A : C.Incidence (tri x y z) T e k) (B : C.Incidence (tri x y z) U e' l)
    (hne : e ≠ e') (ht : ¬ SinglePartner F (tri x y z) T)
    (hu : ¬ SinglePartner F (tri x y z) U) : k = l :=
  C.bookclass_of_lists h hinj hs Q (C.strong_lists h hs (tip_edge _ _ _) (by simp [tri]) hl)
    A B hne ht hu

/-- If a full contact meets an ordinary book, its partner cannot
simultaneously be a different single. -/
theorem Incidence.no_single_of_book (A : C.Incidence S T e k)
    (h : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (hi : i ∈ books (F \ C.B)) (ht : ¬ Disjoint T (support i)) :
    ¬ SinglePartner F S T := by
  obtain ⟨_,_,he,_,f,_,r,_,hr,rfl⟩ := A
  obtain ⟨hi,hic⟩ := mem_filter.mp hi
  have hin (U : Finset (Sym2 V)) (hu : {U} ∈ F) : Disjoint U (support i) := by
    have hn : ({U} : PageGroup _) ≠ i := by rintro rfl; simp at hic
    simpa using (show Disjoint (support {U}) (support i) from
      h.disjoint hu (mem_sdiff.mp hi).1 hn)
  obtain ⟨a,ha,hai⟩ := not_disjoint_iff.mp ht
  have hfi : f ∈ support i := by
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact False.elim (disjoint_left.mp (hin S hs) he hai)
    · exact hai
    exact False.elim (C.tag_out h hr (support_subset_occupied hi hai))
  rintro ⟨U,hu,hn,hmeet⟩
  obtain ⟨b,hb,hbu⟩ := not_disjoint_iff.mp hmeet
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl
  · exact hn (singleton_injective (h.owner hu hs (by simpa using hbu : b ∈ support {U})
      (by simpa using he)))
  · exact disjoint_left.mp (hin U hu) hbu hfi
  · exact C.tag_out h hr (IsFeasible.single_sub (C.single_ordinary hu) hbu)

/-- The explicit version for two contacts meeting ordinary books. -/
theorem bookclass_of_books (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (L : C.Regular S m R) (A : C.Incidence S T e k) (B : C.Incidence S U e' l)
    (hem : e ≠ m) (he'm : e' ≠ m) (hne : e ≠ e')
    (hi : i ∈ books (F \ C.B)) (ht : ¬ Disjoint T (support i))
    (hj : j ∈ books (F \ C.B)) (hu : ¬ Disjoint U (support j)) : k = l :=
  C.bookclass h L A B hem he'm hne (A.no_single_of_book h.feasible L.single hi ht)
    (B.no_single_of_book h.feasible L.single hj hu)

end Tuza.ColorPlan
