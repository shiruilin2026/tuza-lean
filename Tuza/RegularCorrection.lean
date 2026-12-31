import Tuza.RegularMean

/-! # Protection at regular demands

Books, common regular contacts and active requests are protected.
The only remaining possible contact at a regular demand is to a single
outside the regular set which did not request this protection.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2
open Tuza.Credits.Priority (key earlier key_injective)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    (X : C.RegularIndex) {s t : X.sites} {e f r k : Sym2 V} {T : Finset (Sym2 V)}

def demands (s : X.sites) := (X.single s).erase (X.edge s)

theorem member (h : IsFeasible (triangles G) F) (he : e ∈ X.demands s) :
    e ∈ G.edgeSet ∧ e ∈ C.blue :=
  ⟨triangle_subset_edges G ((h.valid _ (X.site s).single).subset (mem_singleton_self _))
      (mem_erase.mp he).2,C.single_edge_blue h (X.site s).single (mem_erase.mp he).2⟩

theorem two (h : IsFeasible (triangles G) F) (s : X.sites) : (X.demands s).card = 2 := by
  rw [demands,card_erase_of_mem (show X.edge s ∈ X.single s from (X.site s).mem)]
  have ht := triangles_triple G _ ((h.valid _ (X.site s).single).subset (mem_singleton_self _))
  exact congrArg (· - 1) ht

theorem of_incidence (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (A : C.Incidence (X.single s) T e k) : e ∈ X.demands s := by
  refine mem_erase.mpr ⟨?_,A.2.2.1⟩
  obtain ⟨a,b,x,hm,hs,L⟩ := (X.site s).unused
  intro he
  exact (L.unused_edge h hi hs).2 ⟨k,he.trans hm ▸ A.any⟩

variable (K : C.BlockKit) (Q : X.Orders) (w : X.sites → Bool) (coin : Bool)
    (π : Equiv.Perm (Sym2 V)) (c : V → Bool) (σ : C.B → Fin 3)

def corrections :=
  univ.biUnion fun s => (X.demands s).biUnion fun e => X.payment K s e w (Q w s e) coin π c σ

def protectedEdges :=
  Cut.select G c C.blue true ∪ K.buy coin σ c ∪ X.corrections K Q w coin π c σ

theorem not_paid (h : IsFeasible (triangles G) F) (he : e ∈ X.demands s)
    (hn : e ∉ X.protectedEdges K Q w coin π c σ) :
    w s = true ∧ K.skip coin e (X.tests s e w (Q w s e) π coin) σ c := by
  have hx : Cut.same c e = false := by
    by_contra! hq
    exact hn (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨Cut.mem_prune.mpr (X.member h he).symm,Bool.eq_true_of_not_eq_false hq⟩)))
  by_contra hfail
  apply hn
  refine mem_union_right _ (mem_biUnion.mpr ⟨s,mem_univ _,
    mem_biUnion.mpr ⟨e,he,?_⟩⟩)
  rw [payment,ite_eq_left ⟨hx,fun H => hfail ⟨H.1.1,H.2⟩⟩]
  exact mem_singleton_self _

theorem protects_books (h : IsFeasible (triangles G) F)
    (he : e ∈ X.demands s) (ht : C.BookContact e T) :
    ¬ Disjoint T (X.protectedEdges K Q w coin π c σ) := by
  obtain ⟨ht',_,_,_,_,heq,_⟩ := (book_contact_iff h).mp ht
  intro hd
  have H := X.not_paid K Q w coin π c σ h he
    (disjoint_left.mp hd (show e ∈ T by rw [heq]; simp))
  obtain ⟨f,hf,hb|hb⟩ := H.2.2 T ht
  · exact disjoint_left.mp hd hf (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨Cut.mem_prune.mpr ⟨hb.1,triangle_subset_edges G ht' hf⟩,hb.2⟩)))
  exact disjoint_left.mp hd hf (mem_union_left _ (mem_union_right _ hb))

theorem protects_regular (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (A : C.CommonContact (X.single s) (X.single t) e f r) :
    ¬ Disjoint {e,f,r} (X.protectedEdges K Q w coin π c σ) := by
  intro hd
  obtain ⟨_,L⟩ := (X.site s).exists_regular h hi
  obtain ⟨_,M⟩ := (X.site t).exists_regular h hi
  have he := X.not_paid K Q w coin π c σ h.feasible
    (show e ∈ X.demands s from mem_erase.mpr ⟨A.demand h.feasible L,A.left⟩)
    (disjoint_left.mp hd (by simp))
  have hf := X.not_paid K Q w coin π c σ h.feasible
    (show f ∈ X.demands t from mem_erase.mpr ⟨A.swap.demand h.feasible M,A.right⟩)
    (disjoint_left.mp hd (by simp))
  rcases lt_trichotomy (key π e) (key π f) with hl|hq|hl
  · have hm := (X.mem_opposing t f w).mpr ⟨s,he.1,r,A.swap⟩
    exact Bool.false_ne_true (he.2.1.1.symm.trans
      (hf.2.1.2 _ (mem_union_left _ (mem_filter.mpr ⟨hm,hl⟩))))
  · exact X.off_opposing s e w h.feasible
      (key_injective π hq ▸ (X.mem_opposing s e w).mpr ⟨t,hf.1,r,A⟩)
  have hm := (X.mem_opposing s e w).mpr ⟨t,hf.1,r,A⟩
  exact Bool.false_ne_true (hf.2.1.1.symm.trans
    (he.2.1.2 _ (mem_union_left _ (mem_filter.mpr ⟨hm,hl⟩))))

theorem residual (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (A : C.Incidence (X.single s) T e k)
    (hd : Disjoint T (X.protectedEdges K Q w coin π c σ)) :
    w s = true ∧ Cut.same c e = false ∧
    ∃ U f r, C.CommonContact (X.single s) U e f r ∧ T = {e,f,r} ∧
      (∀ t, U ≠ X.single t) ∧ Cut.same c f = false ∧ f ∉ (Q w s e).active coin := by
  have he := X.of_incidence h hi A
  obtain ⟨ht,_,_,_,f,hf,r,hr,_,rfl⟩ := A
  have H := X.not_paid K Q w coin π c σ h.feasible he (disjoint_left.mp hd (by simp))
  have hff : Cut.same c f = false := by
    by_contra! hq
    have hm : f ∈ ({e,f,r} : Finset _) := by simp
    exact disjoint_left.mp hd hm (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨Cut.mem_prune.mpr ⟨hf,triangle_subset_edges G ht hm⟩,Bool.eq_true_of_not_eq_false hq⟩)))
  obtain ⟨g,hg,hfg⟩ := mem_biUnion.mp (mem_sdiff.mp hf).1
  rcases h.feasible.valid g (mem_sdiff.mp hg).1 with ⟨U,hU,rfl⟩|⟨u,_,v,_,hne,_,rfl⟩
  · rw [support_singleton] at hfg
    have hs : X.single s ≠ U := by
      intro hu
      have hm := C.red_inter h.feasible ht (by simp : r ∈ _) hr hg
      rw [support_singleton] at hm
      have hl : e ≠ f := by
        have hc := triangles_triple G _ ht
        intro heq
        rw [heq,insert_idem] at hc
        have := card_insert_le f ({r} : Finset _)
        simp only [card_singleton] at this
        omega
      have hc : 1 < (({e,f,r} : Finset _) ∩ U).card :=
        one_lt_card_iff.mpr ⟨e,f,mem_inter.mpr ⟨by simp,hu ▸ (mem_erase.mp he).2⟩,
          mem_inter.mpr ⟨by simp,hfg⟩,hl⟩
      omega
    have D : C.CommonContact (X.single s) U e f r :=
      ⟨(X.site s).single,(mem_sdiff.mp hg).1,hs,(mem_erase.mp he).2,hfg,hr,ht⟩
    refine ⟨H.1,H.2.1.1,_,_,_,D,rfl,?_,hff,?_⟩
    · rintro t rfl
      exact X.protects_regular K Q w coin π c σ h hi D hd
    intro hm
    exact Bool.false_ne_true (hff.symm.trans (H.2.1.2 f (mem_union_right _ hm)))
  exact (X.protects_books K Q w coin π c σ h.feasible he ((book_contact_iff h.feasible).mpr
    ⟨ht,_,hf,_,hr,rfl,_,mem_filter.mpr ⟨hg,card_pair hne⟩,hfg⟩) hd).elim

end
end Tuza.ColorPlan.RegularIndex
