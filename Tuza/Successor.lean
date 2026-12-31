import Tuza.Hard

/-! # From a double page to its two successors (§11) -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {L K : GroupFamily (Sym2 V)} {P : PageGroup (Sym2 V)}
  {x y a b r s w : V} {t u : Finset (Sym2 V)}

theorem IsOptimal.page_forces (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hp : {tri a b x,tri a b y} ∈ L)
    (ht : tri a x r ∈ residual (triangles G) L K)
    (hu : tri b x s ∈ residual (triangles G) L K) (hrs : r ≠ s)
    (hn : ¬Necessary (residual (triangles G) L K) L (tri b x s) s(b,x)) :
    Opposed L s(x,r) s(x,s) := by
  rcases h.double_alternatives hp ht hu hrs with ⟨hq,_⟩|hr
  · have hv := h.rectangle_switch hs hp hq ht
    have hne : tri b x r ≠ tri b x s := by
      intro he
      obtain ⟨_,hxr,hrb⟩ := tri_distinct (mem_residual.mp hv).1
      have hm : s(x,r) ∈ tri b x s := he ▸ (show s(x,r) ∈ tri b x r by simp [tri])
      have hh := endpoint_of_tri hm (by simp : r ∈ s(x,r))
      exact hrs ((hh.resolve_left hrb).resolve_left hxr.symm)
    by_contra hopen
    refine hn ⟨_,hv,hne,by simp [tri],?_⟩
    intro g hg
    by_cases hgp : g = {tri a b x,tri a b y}
    · subst g
      have h₁ := h.spoke_miss hu hp (show s(b,x) ∈ _ by simp [tri]) (by simp [tri])
      have h₂ := h.spoke_miss hv hp (show s(b,x) ∈ _ by simp [tri]) (by simp [tri])
      exact ⟨_,mem_insert_of_mem (mem_singleton_self _),disjoint_union_left.mpr ⟨h₁,h₂⟩⟩
    by_cases hgq : g = {tri r s a,tri r s b}
    · subst g
      have hq' : {tri r s b,tri r s a} ∈ L := by rwa [pair_comm]
      have h₁ := h.spoke_miss hu hq' (show s(b,s) ∈ _ by simp [tri_edges])
        (by rw [Sym2.eq_swap]; simp [tri])
      have h₂ := h.spoke_miss hv hq' (show s(b,r) ∈ _ by simp [tri_edges]) (by simp [tri])
      exact ⟨_,mem_insert_self _ _,disjoint_union_left.mpr ⟨h₁,h₂⟩⟩
    have h₀ : s(b,x) ∉ support g := fun hi => hgp (h.feasible.owner hg hp hi (by simp [tri]))
    have h₁ : s(b,r) ∉ support g := fun hi => hgq (h.feasible.owner hg hq hi (by simp [tri]))
    have h₂ : s(b,s) ∉ support g := fun hi => hgq
      (h.feasible.owner hg hq hi (by rw [Sym2.eq_swap]; simp [tri]))
    by_contra! hhit
    have hside (q) (hq : q ∈ g) : s(x,r) ∈ q ∨ s(x,s) ∈ q := by
      obtain ⟨d,hd,hd'⟩ := not_disjoint_iff.mp (hhit q hq)
      have hmem := subset_support hq hd'
      simp only [mem_union,tri_edges,mem_insert,mem_singleton] at hd
      grind only
    have hex (z : V) (ht' : tri b x z ∈ residual (triangles G) L K) :
        ∃ q ∈ g, s(x,z) ∉ q := by
      obtain ⟨q,hq,hd⟩ := (mem_residual.mp ht').2.1 _ hg
      exact ⟨_,hq,disjoint_left.mp hd (by simp [tri])⟩
    obtain ⟨p₁,hp₁,hn₁⟩ := hex r hv
    obtain ⟨p₂,hp₂,hn₂⟩ := hex s hu
    exact hopen ⟨g,hg,subset_support hp₂ ((hside _ hp₂).resolve_right hn₂),
      subset_support hp₁ ((hside _ hp₁).resolve_left hn₁),hside⟩
  · exact hr


theorem IsFeasible.outgoing_book (h : IsFeasible (triangles G) L)
    (hop : Opposed L s(x,r) s(x,s))
    (hr : s(x,r) ∉ core L) (hs : s(x,s) ∉ core L) :
    ∃ z, {tri x z r,tri x z s} ∈ L := by
  obtain ⟨g,hg,her,hes,hall⟩ := hop
  have hnr : s(x,r) ∉ fixedEdges g := fun hh => hr (mem_biUnion.mpr ⟨_,hg,hh⟩)
  have hns : s(x,s) ∉ fixedEdges g := fun hh => hs (mem_biUnion.mpr ⟨_,hg,hh⟩)
  have hc : g.card = 2 := by
    rcases h.valid _ hg with ⟨v,_,rfl⟩|⟨u,_,v,_,hne,_,rfl⟩
    · rw [fixed_single] at hnr
      rw [support_singleton] at her
      contradiction
    exact card_pair hne
  obtain ⟨a,b,c,d,rfl,hcd,hbase⟩ := (h.valid _ hg).shape hc
  have h₁ := hall (tri a b c) (by simp)
  have h₂ := hall (tri a b d) (by simp)
  rw [fixed_pair,hbase,mem_singleton] at hnr hns
  have hcases : (x = a ∨ x = b) ∧ ((r = c ∧ s = d) ∨ (r = d ∧ s = c)) := by
    simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff] at h₁ h₂
    rw [Sym2.eq_iff] at hnr hns
    have h₃ := (h.valid _ hg).subset (mem_insert_self _ _)
    obtain ⟨hab,hbc,hca⟩ := tri_distinct h₃
    obtain ⟨_,hbd,hda⟩ := tri_distinct ((h.valid _ hg).subset
      (mem_insert_of_mem (mem_singleton_self _)))
    grind (splits := 50) only
  rcases hcases with ⟨rfl|rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨_,hg⟩
  · exact ⟨_,(show {tri x b r,tri x b s} ∈ L by rwa [pair_comm])⟩
  · exact ⟨_,book_swap hg⟩
  · exact ⟨_,book_swap (show {tri a x r,tri a x s} ∈ L by rwa [pair_comm])⟩


theorem IsOptimal.successor (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hn : NoLocal (residual (triangles G) L K) K 6)
    (hp : {tri a b x,tri a b y} ∈ L) (ht : tri a x w ∈ residual (triangles G) L K) :
    ∃ z r s, {tri x z r,tri x z s} ∈ L ∧ r ≠ s ∧
      ∀ u ∈ residual (triangles G) L K, s(a,x) ∈ u ∨ s(b,x) ∈ u →
        s(x,r) ∈ u ∨ s(x,s) ∈ u := by
  have hh := h.every_hard hs hn ht
    (show {tri a b x,tri a b y} ∈ touched L (tri a x w) from
      mem_filter.mpr ⟨hp,not_disjoint_iff.mpr
        ⟨s(a,x),by simp [tri],by simp [tri_edges]⟩⟩)
    (mem_insert_self _ _)
  obtain ⟨r,s,hr,hu,hrs⟩ := h.hard_disjoint hp ht hh
  have hop := h.page_forces hs hp hr hu hrs (h.no_necessary hs hn hu (by simp [tri]))
  have hncore {v t : V} (hm : tri v x t ∈ residual (triangles G) L K) :
      s(x,t) ∉ core L := disjoint_left.mp (mem_residual.mp hm).2.1.disjoint_core (by simp [tri])
  obtain ⟨z,hz⟩ := h.feasible.outgoing_book hop (hncore hr) (hncore hu)
  refine ⟨z,r,s,hz,hrs,?_⟩
  intro u hm he
  rcases he with hax | hbx
  · obtain ⟨v,rfl⟩ := third_vertex hm hax
    by_cases hvs : v = s
    · exact Or.inr (by subst v; simp [tri])
    have hnew := h.page_forces hs hp hm hu hvs (h.no_necessary hs hn hu (by simp [tri]))
    have heq := h.feasible.opposed_unique hop.symm hnew.symm (hncore hu) (hncore hr)
      (hncore hm) (tri_distinct (mem_residual.mp hr).1).2.1
      (tri_distinct (mem_residual.mp hm).1).2.1
    exact Or.inl (by rw [heq]; simp [tri])
  · obtain ⟨v,rfl⟩ := third_vertex hm hbx
    by_cases hrv : r = v
    · exact Or.inl (by rw [hrv]; simp [tri])
    have hnew := h.page_forces hs hp hr hm hrv (h.no_necessary hs hn hm (by simp [tri]))
    have heq := h.feasible.opposed_unique hop hnew (hncore hr) (hncore hu)
      (hncore hm) (tri_distinct (mem_residual.mp hu).1).2.1
      (tri_distinct (mem_residual.mp hm).1).2.1
    exact Or.inr (by rw [heq]; simp [tri])

end Tuza
