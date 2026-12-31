import Tuza.RegularOneGeometry

/-! # Type one. The demand without a book has degree at most two -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z u v d t b a : V} {i j p : PageGroup (Sym2 V)}
    {S T R U : Finset (Sym2 V)} {m r w : Sym2 V}

theorem CommonContact.no_both_tips (A : C.CommonContact (tri x y z) T s(y,z) w r)
    (h : IsOptimal (triangles G) F) (B : C.SpokeAt x z u) (he : s(z,u) ∉ extended G F)
    (P : C.Pages x b d u) (Q : C.Pages d a y t) (M : C.Regular T s(b,t) R)
    (hs : {S} ∈ F) (hy : s(b,y) ∈ S) (hne : T ≠ S) : False := by
  have hv := (h.feasible.valid _ M.single).subset (mem_singleton_self _)
  have hby : G.Adj b y := triangle_subset_edges G
    ((h.feasible.valid _ hs).subset (mem_singleton_self _)) hy
  have ht : t ≠ z := by
    intro heq
    subst t
    have hu := P.flip.reverse.spoke h.feasible
    have hzu : G.Adj z u := triangle_subset_edges G B.triangle (by simp [tri] : s(z,u) ∈ _)
    exact M.no_contact h.feasible rfl hu.nonbase (hu.adj h.feasible) hzu (.inl he)
  have hb : b ≠ z := by
    intro heq
    subst b
    exact P.base_not_single h.feasible A.first (tip_edge _ _ _)
  obtain ⟨v,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := A.split
  · have hm := triangle_ends hv M.unused A.right (by simp : b ∈ s(b,t))
      (by simp : y ∈ s(y,v)) hby.ne
    exact hne (dominate_exception_unique h.feasible M.single hs hm hy)
  have hv' := (M.endpoint h.feasible A.right).resolve_left
    (by simp [ht.symm,hb.symm] : z ∉ s(b,t))
  rcases Sym2.mem_iff.mp hv' with rfl|rfl
  · exact C.red_out h.feasible A.red (IsFeasible.single_sub (C.single_ordinary hs)
      (by rw [eq_swap]; exact hy))
  have hyv : G.Adj y v := triangle_subset_edges G A.triad (by simp : s(y,v) ∈ _)
  exact (Q.spoke h.feasible).rev.no_red_pair h (Q.reverse.spoke h.feasible).rev hyv A.red

namespace RegularIndex
open Tuza.Credits.RegularPlan
variable {X : C.RegularIndex}

theorem edge_card_one (X : C.RegularIndex) (h : IsFeasible (triangles G) F)
    {N : Finset X.sites} {e : Sym2 V} (hn : ∀ t ∈ N, e ∈ X.single t) : N.card ≤ 1 :=
  card_le_one.mpr fun _ ha _ hb => X.site_owner h (hn _ ha) (hn _ hb)

namespace Frame
variable {r : X.rows} (A : X.Frame r x y z d i j)
    (h : IsOptimal (triangles G) F) (B : C.SpokeAt x z u)
    (he : s(z,u) ∉ extended G F)
include A h B he

theorem nonexception (hinj : C.DistinctInputs) (P : C.Pages x b d u)
    (hi : i = pairBook x b d u) {N : Finset X.sites}
    (hs : N ⊆ X.through (X.owner r) s(y,z))
    (hn : ∀ t ∈ N, s(y,u) ∉ X.single t) : N.card ≤ 1 := by
  subst i
  have hout : s(b,d) ∉ support j := disjoint_left.mp
    ((h.feasible.mono sdiff_subset).disjoint (mem_filter.mp P.mem).1
      (mem_filter.mp A.books.choice.right).1 A.books.choice.diff)
    (by simp [pairBook,book_sides])
  have step (q) (hq : q ∈ N) : ∃ w f, C.CommonContact (tri x y z) (X.single q) s(y,z) w f := by
    rw [← A.site]
    exact X.mem_through.mp (hs hq)
  have aux (q) (hq : q ∈ N) :
      ∃ R, C.Regular (X.single q) (X.edge q) R ∧
        s(b,d) ∈ R.erase (X.edge q) ∧ ∃ f ∈ R.erase (X.edge q),
          f ∈ C.conflictSet s(y,d) ∧ s(b,d) ≠ f := by
    obtain ⟨R,M⟩ := (X.site q).exists_regular h hinj
    obtain ⟨_,_,H⟩ := step q hq
    have L := X.regular r
    rw [A.site,A.edge,A.choice] at L
    exact ⟨_,M,H.right_conflict h L B he P M (hn q hq) A.books⟩
  obtain ⟨a,t,hj|hj⟩ := spoke_pages h.feasible A.books.choice.right
    A.books.choice.second A.books.choice.second_spoke
  · subst j
    have Q : C.Pages y a d t := ⟨A.books.choice.right⟩
    refine X.edge_card_one h.feasible (e := s(b,y)) ?_
    intro q hq
    obtain ⟨R,M,hb,f,hf,hcf,hne⟩ := aux q hq
    exact Q.first_unused h.feasible M hb hf hcf hne hout ▸ M.unused
  subst j
  have Q : C.Pages d a y t := ⟨A.books.choice.right⟩
  have hcases (q) (hq : q ∈ N) :
      X.edge q = s(b,y) ∨ X.edge q = s(b,t) := by
    obtain ⟨R,M,hb,f,hf,hcf,hne⟩ := aux q hq
    exact Q.second_unused h.feasible M hb hf hcf hne hout
  by_cases hby : ∃ q ∈ N, X.edge q = s(b,y)
  · obtain ⟨q,hq,hq'⟩ := hby
    refine X.edge_card_one h.feasible (e := s(b,y)) ?_
    intro v hv
    rcases hcases v hv with hve|hve
    · exact hve ▸ (X.site v).mem
    obtain ⟨_,_,H⟩ := step v hv
    obtain ⟨R,M⟩ := (X.site v).exists_regular h hinj
    rw [hve] at M
    have hvq : X.single v ≠ X.single q := by
      intro heq
      have he := X.single_inj heq
      have := Q.distinct h.feasible
      subst v
      rw [hq',Sym2.eq_iff] at hve
      grind only
    exact (H.no_both_tips h B he P Q M (X.site q).single (hq' ▸ (X.site q).mem) hvq).elim
  refine X.edge_card_one h.feasible (e := s(b,t)) ?_
  intro q hq
  have heq := (hcases q hq).resolve_left (fun hh => hby ⟨q,hq,hh⟩)
  exact heq ▸ (X.site q).mem

theorem type_one_degree (hinj : C.DistinctInputs) (hn : ¬ C.HasBasicSpoke s(y,z)) :
    (X.through (X.owner r) s(y,z)).card ≤ 2 := by
  have hud : u ≠ d := by
    intro hud
    subst u
    exact hn ⟨_,(A.books.also_right h B).basic he⟩
  obtain ⟨b,hb⟩ := A.books.opposed_book h B hud
  have P : C.Pages x b d u := ⟨by unfold pairBook; rw [← hb]; exact A.books.choice.left⟩
  let N := X.through (X.owner r) s(y,z)
  have h₁ := X.edge_card_one h.feasible (N := N.filter fun t => s(y,u) ∈ X.single t)
    (e := s(y,u)) (fun _ ht => (mem_filter.mp ht).2)
  have h₂ := A.nonexception h B he hinj P hb (N := N.filter fun t => s(y,u) ∉ X.single t)
    (filter_subset _ _) (fun _ ht => (mem_filter.mp ht).2)
  have hc := card_filter_add_card_filter_not (s := N) (fun t => s(y,u) ∈ X.single t)
  change N.card ≤ 2
  omega

end Frame
end RegularIndex
end Tuza.ColorPlan
