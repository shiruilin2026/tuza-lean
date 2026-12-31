import Tuza.LateFourBuy

/-! # The four-ticket bound for two common option reds (§21) -/
namespace Tuza.Requests.Four
open Finset Sym2 Tickets ColorPlan
open Credits (bit halfPow)
open scoped BigOperators
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z u v w : V}


theorem option_trial (h : IsFeasible (triangles G) F) (A : C.TicketUse z v x) :
    C.Trial s(x, z) s(z, v) :=
  ⟨A.base.blue h, _, .inl A.red.rev.out, by rw [←tri_edges, tri_rotate]; exact A.triangle h⟩

theorem ordinary_trial (h : IsFeasible (triangles G) F) (A : TicketSingle F x u)
    (B : TicketSingle F x z) (U : TicketOuter G F z u) : C.Trial s(x, z) s(x, u) := by
  have ht := triangle_mem G (B.adj h) U.adj (A.adj h).symm
  obtain ⟨_, hs, he⟩ := A
  exact ⟨C.single_edge_blue h hs he, _, .inl U.out, by rw [← book_sides]; exact ht⟩

theorem three_rate (h : IsFeasible (triangles G) F)
    (D : C.DoubleOption x z y v w) (A : TicketSingle F x u)
    (U : TicketOuter G F z u) : mass (Ftest x z u v w) ≤ 7/16 := by
  have hf : C.Tests s(x, z) {s(x, u), s(z, v), s(z, w)} := by
    intro p hp
    rw [mem_insert, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact ordinary_trial h A D.xu.single.rev U
    · exact option_trial h D.xu
    exact option_trial h D.xv
  have hh := demand_rate h (D.xu.single.rev.adj h) hf
  have hl := Credits.halfPow_anti
    (show ({s(x, u), s(z, v), s(z, w)} : Finset _).card ≤ 3 from card_le_three)
  rw [show halfPow 3 = 1/8 by decide +kernel] at hl
  unfold Ftest
  linarith only [hh, hl]

theorem size_bound (hn : [x, z, y, u, v, w].Nodup) :
    (𝔼 c, ((pay x y z u v w c).card : ℚ)) + 3/32 ≤
      mass (Ftest x z u v w) + mass (Gtest y z u) + mass (Htest x y v w) := by
  have he : (𝔼 c, ((pay x y z u v w c).card : ℚ)) + mass (old x y z u v w) +
      mass (first x y z u v w) + mass (second x y z u v w) ≤
      mass (Ftest x z u v w) + mass (Gtest y z u) + mass (Htest x y v w) := by
    unfold mass
    simp only [← expect_add_distrib]
    exact expect_le_expect fun c _ => saving x y z u v w c
  rw [old, first, second, rate hn, rate hn, rate hn] at he
  linarith only [he]

/-- The budget includes four light ticket prices and two doubled prices
on heads. The tail purchases are an explicit set of physical edges. -/
theorem total (h : IsFeasible (triangles G) F) (D : C.DoubleOption x z y v w)
    (A : TicketSingle F x u) (B : TicketSingle F y u) (U : TicketOuter G F z u) :
    4 * (27/4) + 2 * (15/2) + 44 * (𝔼 c, ((pay x y z u v w c).card : ℚ)) ≤ 677/8 ∧
    ∀ c, Covers x y z u v w c (pay x y z u v w c) := by
  refine ⟨?_, covers x y z u v w⟩
  have h₁ := three_rate h D A U
  have h₂ : mass (Gtest y z u) = 1/4 := by
    apply activation (G := G) (r := s(z, u))
    rw [←book_sides]
    have hzy : G.Adj z y := h.occupied_edges (IsFeasible.single_sub D.single
      (by simp [tri] : s(z, y) ∈ _))
    exact triangle_mem G hzy.symm U.adj (B.adj h).symm
  have h₃ : mass (Htest x y v w) ≤ 3/8 :=
    double_rate h (D.yu.single.rev.adj h) (option_trial h D.yu) (option_trial h D.yv)
  linarith only [size_bound (distinct h D A B U), h₁, h₂, h₃]

end
end Tuza.Requests.Four
