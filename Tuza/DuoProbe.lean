import Tuza.DuoLights

/-! # The two conditional users at a short spoke
Retain the specified spoke when choosing the extra bit. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {a b x y : V} {S T : Finset (Sym2 V)} {e f r k d : Sym2 V}
    {D : Tickets.Tests V}

theorem TicketUse.duo_probe (J : C.TicketUse b x a) (h : IsFeasible (triangles G) F)
    (hs : {S} ∈ F) (hb : s(b, a) ∈ S) (he : e ∈ S) (A : C.NamedSpoke e f r)
    (either : e = s(b, a) ∨ r = s(x, a))
    (sole : e = s(b, a) → ∀ T, C.BasicSpoke e T → T = {e, f, r})
    (free : e ≠ s(b, a) → ¬ C.HasBasicSpoke s(b, a)) :
    ∃ y t, C.TicketProbe b x a y t ∧
      ∀ c : V → Bool, c b ≠ c x → c a = c x → ¬Requests.act e f c → spin b y t c := by
  have ht := A.triangle
  have hr := triangle_subset_edges G ht (by simp : r ∈ _)
  obtain ⟨u, v, y, rfl, rfl, rfl, heq⟩ := named_contact ht rfl
  rcases either with hq|hq
  · have hu := sole hq
    rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · refine ⟨y, true, ⟨J, .first A.partner ⟨hr, A.red⟩ (fun T hT => (hu T hT).trans heq)⟩, ?_⟩
      intro c hn he
      simp only [Requests.act, Simultaneous, Cut.same_mk, spin, he]
      cases hb : c u <;> cases hx : c x <;> cases c y <;> simp [hb, hx] at hn ⊢
    refine ⟨y, false, ⟨J, .second A.partner ⟨hr, A.red⟩ ?_⟩, ?_⟩
    case refine_2 =>
      intro c hn he
      simp only [Requests.act, Simultaneous, Cut.same_mk, spin, he]
      cases hb : c v <;> cases hx : c x <;> cases c y <;> simp [hb, hx] at hn ⊢
    rw [eq_swap (a := u) (b := v)] at hu
    exact fun T hT => (hu T hT).trans (by rw [pair_comm, ← book_sides])
  have hS := (h.valid _ hs).subset (mem_singleton_self _)
  obtain ⟨z, hz⟩ : ∃ z, S = tri b a z := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := (mem_triangles G).mp hS
    exact page_form hb
  subst S
  have hn : x ≠ z := by
    rintro rfl
    exact TicketSingle.no_outer ⟨_, hs, by rw [eq_swap]; simp [book_sides]⟩ J.red
  have hxa := J.red.adj.ne
  have hxb := (J.base.adj h).ne.symm
  have hba := (J.single.adj h).ne
  have hy := (A.partner.adj h).ne
  have hnv : u ≠ b ∨ y ≠ x := by
    by_cases hu : u = b
    · exact .inr fun hh => J.base.no_spoke (by subst u; subst y; exact A.partner)
    exact .inl hu
  rw [book_sides, mem_insert, mem_insert, mem_singleton] at he
  simp only [Sym2.eq_iff] at he hq
  obtain ⟨rfl, rfl, rfl⟩ : u = z ∧ v = a ∧ y = x := by grind only
  have hd := tri_distinct hS
  refine ⟨u, false, ⟨J, .shared A.partner.rev hs (free (by rw [Ne, Sym2.eq_iff]; grind only))⟩, ?_⟩
  intro c hn he
  simp only [Requests.act, Simultaneous, Cut.same_mk, spin, he]
  cases hb : c b <;> cases hx : c y <;> cases c u <;> simp [hb, hx] at hn ⊢


def ConditionalUser (C : ColorPlan G F) (S T : Finset (Sym2 V)) (e f : Sym2 V) :=
  ∃ N : C.Nomination, N.contact = T ∧ N.demand ∈ S ∧ N.role = .heads ∧ N.paired = false ∧
    ∀ c, N.active c → ¬ Requests.act e f c → spin N.b N.y N.flag c

theorem NamedSpoke.conditional {g m s : Sym2 V}
    (A : C.NamedSpoke e f r) (h : IsFeasible (triangles G) F)
    (hs : {S} ∈ F) (he : e ∈ S) (hg : g ∈ S) (H : C.ExteriorOption g s)
    (ht : {g, m, s} ∈ triangles G) (either : e = g ∨ r = s)
    (sole : ∀ T, C.BasicSpoke e T → T = {e, f, r})
    (free : e ≠ g → ¬ C.HasBasicSpoke g) : C.ConditionalUser S {g, m, s} e f := by
  obtain ⟨m', d, hc, hu⟩ := H.triangle
  obtain rfl := partner_of_same_red ht hu
  obtain ⟨b, a, x, rfl, rfl, rfl, heq⟩ := named_contact ht rfl
  have J : C.TicketUse b x a := ⟨⟨_, hc⟩, ⟨_, hs, hg⟩, TicketOuter.rev
    ⟨triangle_subset_edges G ht (by simp : s(a, x) ∈ _), H.1⟩⟩
  obtain ⟨y, t, P, hp⟩ := J.duo_probe h hs hg he A
    (either.imp_right (fun he => he.trans eq_swap)) (fun _ => sole) free
  let N := Nomination.conditional P false
  refine ⟨N, ?_, hg, rfl, rfl, ?_⟩
  · exact (tri_swap_last b x a).trans heq.symm
  intro c ha
  exact hp c (N.bits ha).1 (N.bits ha).2

theorem conditional_site {U : Finset (Finset (Sym2 V))}
    (h : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (A : ∀ T ∈ U, C.ConditionalUser S T e f) :
    ∃ P : C.TicketSite S, P.DuoRoles ∧ P.fee = U.card * 5 ∧
      ∀ (K : C.BlockKit) σ c T, T ∈ U → ¬K.secured true σ c T →
        ¬ Requests.act e f c → P.Due T true c := by
  obtain ⟨P, _, hp⟩ := TicketSite.conditional_receipt h hs (Requests.act e f) (U := U) A
  exact ⟨P, hp⟩

end Tuza.ColorPlan
