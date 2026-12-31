import Tuza.TicketMixed
import Tuza.RequestGeometry

/-! # Producing ticket rows from the contact lists

A same-demand conditional contact determines one of the first two
rows. Sharing the exterior edge on the same single forces the third
row. For an individual use, the extra-bit test is exactly inactivity
of the specified request.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {a b x y : V} {S T : Finset (Sym2 V)} {e f r k d : Sym2 V}
    {D : Tickets.Tests V}

theorem ticket_use_of_triangle (ht : {e,s(b,x),r} ∈ triangles G)
    (hs : {S} ∈ F) (he : e ∈ S) (hb : C.Calls s(b,x) d) (hr : r ∉ extended G F) :
    ∃ a, (C.TicketUse b x a ∧ e = s(b,a) ∧ r = s(x,a)) ∨
      (C.TicketUse x b a ∧ e = s(x,a) ∧ r = s(b,a)) := by
  have hh := triangle_subset_edges G ht (by simp : r ∈ _)
  rw [insert_comm] at ht
  obtain ⟨u,v,a,hb',rfl,rfl,_⟩ := named_contact ht rfl
  rcases Sym2.eq_iff.mp hb' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,.inl ⟨⟨⟨_,hb⟩,⟨_,hs,he⟩,⟨hh,hr⟩⟩,rfl,rfl⟩⟩
  exact ⟨_,.inr ⟨⟨(show C.TicketBase _ _ from ⟨_,hb⟩).rev,⟨_,hs,he⟩,⟨hh,hr⟩⟩,rfl,rfl⟩⟩

theorem TicketBase.no_spoke (B : C.TicketBase b x) (H : C.OrdinarySpoke s(b,x)) : False := by
  obtain ⟨_,g,hg,hf,_⟩ := B
  obtain ⟨_,_,_,hn⟩ := H
  exact hn (mem_biUnion.mpr ⟨g,(mem_filter.mp (C.ordinary hg)).1,hf⟩)

theorem TicketUse.probe (J : C.TicketUse b x a) (h : IsFeasible (triangles G) F)
    (hs : {S} ∈ F) (hb : s(b,a) ∈ S) (he : e ∈ S) (A : C.NamedSpoke e f r)
    (either : e = s(b,a) ∨ r = s(x,a))
    (sole : e = s(b,a) → ∀ T, C.BasicSpoke e T → T = {e,f,r})
    (free : e ≠ s(b,a) → ¬ C.HasBasicSpoke s(b,a)) :
    ∃ y t, C.TicketProbe b x a y t := by
  have ht := A.triangle
  have hr := triangle_subset_edges G ht (by simp : r ∈ _)
  obtain ⟨u,v,y,rfl,rfl,rfl,heq⟩ := named_contact ht rfl
  rcases either with hq|hq
  · have hu := sole hq
    rcases Sym2.eq_iff.mp hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨y,true,J,.first A.partner ⟨hr,A.red⟩ (fun T hT => (hu T hT).trans heq)⟩
    refine ⟨y,false,J,.second A.partner ⟨hr,A.red⟩ ?_⟩
    rw [eq_swap (a := u) (b := v)] at hu
    exact fun T hT => (hu T hT).trans (by rw [pair_comm,← book_sides])
  have hS := (h.valid _ hs).subset (mem_singleton_self _)
  obtain ⟨z,hz⟩ : ∃ z, S = tri b a z := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := (mem_triangles G).mp hS
    exact page_form hb
  subst S
  have hn : x ≠ z := by
    rintro rfl
    exact TicketSingle.no_outer ⟨_,hs,by rw [eq_swap]; simp [book_sides]⟩ J.red
  have hxa := J.red.adj.ne
  have hxb := (J.base.adj h).ne.symm
  have hba := (J.single.adj h).ne
  have hy := (A.partner.adj h).ne
  have hnv : u ≠ b ∨ y ≠ x := by
    by_cases hu : u = b
    · exact .inr fun hh => J.base.no_spoke (by subst u; subst y; exact A.partner)
    exact .inl hu
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  simp only [Sym2.eq_iff] at he hq
  obtain ⟨rfl,rfl,rfl⟩ : u = z ∧ v = a ∧ y = x := by grind only
  have hd := tri_distinct hS
  exact ⟨u,false,J,.shared A.partner.rev hs (free (by rw [Ne,Sym2.eq_iff]; grind only))⟩

theorem ShortMixed.individual (P : C.ShortMixed b x a y e f r)
    (hs : ∀ k, C.BasicKey f k → k = r) :
    ∃ t, C.Individual b x a y t ∧ ∀ c : V → Bool, c b ≠ c x → c a = c x →
      (¬Simultaneous c e f ↔ (c y == c b) = t) := by
  rcases P.row with ⟨rfl,rfl,_,h₁,h₂⟩|⟨rfl,rfl,rfl,h₁,h₂⟩|⟨rfl,rfl,_,h₁,h₂⟩
  · refine ⟨true,⟨P.toTicketUse,.first h₁ h₂⟩,fun c hn he => ?_⟩
    simp [Simultaneous,he,hn]
    exact eq_comm
  · refine ⟨false,⟨P.toTicketUse,.second h₁ h₂ hs⟩,fun c hn he => ?_⟩
    simp only [Simultaneous,Cut.same_mk,he]
    cases hb : c b <;> cases hx : c x <;> cases c y <;> simp [hb,hx] at hn ⊢
  refine ⟨false,⟨P.toTicketUse,.shared ⟨_,h₁,tip_edge _ _ _⟩ ⟨_,h₁,by simp [tri]⟩ h₂⟩,
    fun c hn he => ?_⟩
  simp only [Simultaneous,Cut.same_mk,he]
  cases hb : c b <;> cases hx : c x <;> cases c y <;> simp [hb,hx] at hn ⊢

end Tuza.ColorPlan
