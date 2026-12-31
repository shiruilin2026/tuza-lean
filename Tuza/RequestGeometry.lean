import Tuza.RequestBits
import Tuza.RegularNeighbors
import Tuza.TicketPairPay

/-! # Geometry of the restricted D′ request (§19)

The base is bx, the single edge ba and exterior edge xa. The request
shares ba or xa. When the fourth vertex equals the light user's tip,
only the orientation with ay single and by exterior can survive. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {b x a y z : V}
  {e f r : Sym2 V} {S T : Finset (Sym2 V)}

structure ShortMixed (C : ColorPlan G F) (b x a y : V) (e f r : Sym2 V) : Prop extends
    C.TicketUse b x a where
  row : (e = s(b, a) ∧ f = s(b, y) ∧ r = s(a, y) ∧
        TicketSingle F b y ∧ TicketOuter G F a y) ∨
    (e = s(b, a) ∧ f = s(a, y) ∧ r = s(b, y) ∧
        TicketSingle F a y ∧ TicketOuter G F b y) ∨
    (e = s(a, y) ∧ f = s(x, y) ∧ r = s(x, a) ∧
        {tri b a y} ∈ F ∧ TicketSingle F x y)

theorem TicketUse.short_mixed (J : C.TicketUse b x a) (h : IsFeasible (triangles G) F)
    (A : C.CommonContact S T e f r) (hs : s(b, a) ∈ S) (hr : r ∉ extended G F)
    (he : e = s(b, a) ∨ r = s(x, a)) : ∃ y, C.ShortMixed b x a y e f r := by
  have htri : S ∈ triangles G := (h.valid _ A.first).subset (mem_singleton_self _)
  have hf : ∃ T, {T} ∈ F ∧ f ∈ T := ⟨_, A.second, A.right⟩
  have hred := triangle_subset_edges G A.triad (by simp : r ∈ _)
  obtain ⟨u, v, y, rfl, rfl, rfl, _⟩ := named_contact A.triad rfl
  rcases he with he|he
  · rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · exact ⟨y, J, .inl ⟨rfl, rfl, rfl, hf, hred, hr⟩⟩
    exact ⟨y, J, .inr (.inl ⟨eq_swap, rfl, rfl, hf, hred, hr⟩)⟩
  have hm := A.left
  obtain ⟨z, hz⟩ : ∃ z, S = tri b a z := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := (mem_triangles G).mp htri
    exact page_form hs
  subst S
  have hxa := J.red.adj.ne
  have hxb := (J.base.adj h).ne.symm
  have hxz : x ≠ z := by
    intro hh
    subst z
    exact TicketSingle.no_outer ⟨_, A.first, by rw [eq_swap]; simp [book_sides]⟩ J.red
  rw [book_sides, mem_insert, mem_insert, mem_singleton] at hm
  simp only [Sym2.eq_iff] at he hm
  obtain ⟨rfl, rfl, rfl⟩ : u = z ∧ v = a ∧ y = x := by
    have hba := (J.single.adj h).ne
    have hna := (show G.Adj u y from triangle_subset_edges G A.triad
      (by simp : s(u, y) ∈ _)).ne
    have hnv : u ≠ b ∨ y ≠ x := by
      by_cases hu : u = b
      · exact .inr fun hh => J.base.no_single h (by subst u; subst y; exact hf)
      exact .inl hu
    grind only
  exact ⟨u, J, .inr (.inr ⟨eq_swap, eq_swap, eq_swap, A.first, by
    exact TicketSingle.rev hf⟩)⟩

namespace ShortMixed
variable (D : C.ShortMixed b x a y e f r)
include D

theorem distinct (h : IsFeasible (triangles G) F) : y ≠ b ∧ y ≠ x ∧ y ≠ a := by
  rcases D.row with ⟨_, _, _, hp, hr⟩|⟨_, _, _, hp, hr⟩|⟨_, _, _, hs, hp⟩
  · exact ⟨(hp.adj h).ne.symm, fun hn => D.base.no_single h (hn ▸ hp), hr.adj.ne.symm⟩
  · exact ⟨hr.adj.ne.symm, fun hn => TicketSingle.no_outer (hn ▸ hp) D.red.rev,
      (hp.adj h).ne.symm⟩
  have hn := tri_distinct ((h.valid _ hs).subset (mem_singleton_self _))
  exact ⟨hn.2.2, (hp.adj h).ne.symm, hn.2.1.symm⟩

theorem common : ∃ q, q ∈ ({e, f, r} : Finset _) ∧ q ∈ tri b x a := by
  rcases D.row with ⟨rfl, _⟩|⟨rfl, _⟩|⟨_, _, rfl, _⟩
  · exact ⟨s(b, a), by simp, by simp [book_sides]⟩
  · exact ⟨s(b, a), by simp, by simp [book_sides]⟩
  exact ⟨s(x, a), by simp, by simp [book_sides]⟩

theorem triangle (h : IsFeasible (triangles G) F) : {e, f, r} ∈ triangles G := by
  rcases D.row with ⟨rfl, rfl, rfl, hp, hr⟩|⟨rfl, rfl, rfl, hp, hr⟩|
    ⟨rfl, rfl, rfl, hs, hp⟩
  · rw [← book_sides]
    exact triangle_mem G (D.single.adj h) hr.adj (hp.adj h).symm
  · rw [pair_comm, ← book_sides]
    exact triangle_mem G (D.single.adj h) (hp.adj h) hr.adj.symm
  have ha : TicketSingle F a y := ⟨_, hs, by simp [book_sides]⟩
  rw [eq_swap (a := x) (b := y), ← tri]
  exact triangle_mem G (ha.adj h) (hp.adj h).symm D.red.adj

/-- The coincidence determines the light-use orientation. -/
theorem coincident (h : IsOptimal (triangles G) F)
    (H : C.TicketUse b x y ∨ C.TicketUse x b y) :
    e = s(b, a) ∧ f = s(a, y) ∧ r = s(b, y) ∧ TicketSingle F a y ∧ C.TicketUse x b y := by
  rcases D.row with ⟨_, _, _, hp, hr⟩|⟨he, hf, hr, hp, ho⟩|⟨_, _, _, hs, hp⟩
  · rcases H with H|H
    · exact (D.red.no_triangle h hr.rev H.red).elim
    exact (hp.no_outer H.red).elim
  · exact ⟨he, hf, hr, hp, H.resolve_left fun H => H.single.no_outer ho⟩
  rcases H with H|H
  · exact (hp.no_outer H.red).elim
  exact (TicketSingle.no_outer ⟨_, hs, tip_edge _ _ _⟩ H.red).elim

/-- The large class needs a unique basic option at its short demand.
Here A and E give two distinct keys at the opposite demand. -/
theorem second_basic (h : IsOptimal (triangles G) F)
    (H : C.TicketUse b x y ∨ C.TicketUse x b y) :
    C.BasicKey f r ∧ C.BasicKey f s(x, a) ∧ r ≠ s(x, a) ∧
      C.BasicKey s(x, y) s(x, a) ∧ tri x b y ∈ C.baseTriangles s(x, y) := by
  obtain ⟨rfl, rfl, rfl, hp, L⟩ := D.coincident h H
  have hE : {s(a, y), s(x, y), s(x, a)} ∈ triangles G := by
    rw [eq_swap (a := x) (b := y), ← tri]
    exact triangle_mem G (hp.adj h.feasible) (L.single.adj h.feasible).symm D.red.adj
  obtain ⟨_, hs, he⟩ := D.single
  obtain ⟨_, ht, hf⟩ := hp
  obtain ⟨_, hg, hl⟩ := L.single
  refine ⟨⟨L.red.out, _, C.single_nonbase h.feasible hs he,
    by rw [insert_comm]; exact D.triangle h.feasible⟩,
    ⟨D.red.out, _, C.single_nonbase h.feasible hg hl, hE⟩, ?_,
    ⟨D.red.out, _, C.single_nonbase h.feasible ht hf, by rw [insert_comm]; exact hE⟩,
    L.contact h.feasible⟩
  rw [Ne, Sym2.eq_iff]
  exact fun hn => hn.elim (fun hq => (D.base.adj h.feasible).ne hq.1)
    (fun hq => (D.single.adj h.feasible).ne hq.1)

end ShortMixed
end Tuza.ColorPlan
