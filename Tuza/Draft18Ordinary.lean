import Tuza.Draft18Protect
import Tuza.DuoProbe

/-! # The Section 15 U rule as a two-branch use in Section 18
On joint activation use the common demand or the common red. On
activation of the basic contact alone use its red. The joint register
pays for the exterior addition only when the basic contact is inactive.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open Tuza.Requests (act act_local Hits)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S : Finset (Sym2 V)} {e f r g p t : Sym2 V} {N : C.Nomination}
    (h : IsOptimal (triangles G) F)

namespace NamedSpoke

def direct18 (e f r g p : Sym2 V) (c : V → Bool) : Finset (Sym2 V) :=
  if act e f c then {if e = g ∧ act g p c then e else r} else ∅

def pay18 (C : ColorPlan G F) (e f r g p : Sym2 V) : C.MarkBuy :=
  fun _ _ c => direct18 e f r g p c

def tally18 (C : ColorPlan G F) (e f r g p : Sym2 V) : C.MarkTally :=
  fun _ _ c => (direct18 e f r g p c).card

theorem local18 (C : ColorPlan G F) (e f r g p : Sym2 V) :
    C.MarkBound (pay18 C e f r g p) (tally18 C e f r g p) 8 1 := by
  refine MarkBound.exact_size fun _ => ?_
  apply (act_local e f).by_two (act_local g p)
  intro c d ha hb
  simp [pay18,direct18,ha,hb]

theorem price18 (A : C.NamedSpoke e f r) (g p : Sym2 V) :
    C.tallyWeight (tally18 C e f r g p) = 29 := by
  have hc (c : V → Bool) : ((direct18 e f r g p c).card : ℚ) = Credits.bit (act e f c) := by
    by_cases hx : act e f c <;> simp [direct18,Credits.bit,hx]
  change C.tallyWeight (fun b σ c => ((pay18 C e f r g p b σ c).card : ℝ)) = _
  rw [C.tally_exact]
  have hm := Tuza.Requests.activation A.triangle
  unfold mass at hm
  simp only [markBill,pay18,hc,Fintype.expect_const,hm]
  norm_num

/-- The ordinary U row promises exactly the activation test used later
by the common book. The original short-spoke test is retained. -/
theorem nomination18 (A : C.NamedSpoke e f r) (hs : {S} ∈ F) (he : e ∈ S) (hg : g ∈ S)
    (H : C.ExteriorOption g t) (ht : {g,p,t} ∈ triangles G) (either : e = g ∨ r = t)
    (sole : ∀ T, C.BasicSpoke e T → T = {e,f,r})
    (free : e ≠ g → ¬ C.HasBasicSpoke g) (hv : IsFeasible (triangles G) F) :
    ∃ N : C.Nomination, N.Conditional18 g p t e f ∧
      ∀ c, N.active c → ¬ act e f c → spin N.b N.y N.flag c := by
  obtain ⟨m,d,hc,hu⟩ := H.triangle
  obtain rfl := partner_of_same_red ht hu
  obtain ⟨b,a,x,rfl,rfl,rfl,heq⟩ := named_contact ht rfl
  have J : C.TicketUse b x a := ⟨⟨_,hc⟩,⟨_,hs,hg⟩,TicketOuter.rev
    ⟨triangle_subset_edges G ht (by simp : s(a,x) ∈ _),H.1⟩⟩
  obtain ⟨y,t,P,hp⟩ := J.duo_probe hv hs hg he A
    (either.imp_right (fun he => he.trans eq_swap)) (fun _ => sole) free
  let N := Nomination.conditional P true
  have hbit (c) (ha : N.active c) := hp c (N.bits ha).1 (N.bits ha).2
  refine ⟨N,⟨rfl,rfl,rfl,(tri_swap_last b x a).trans heq.symm,?_⟩,hbit⟩
  exact fun _ c ha hn => ⟨ha,hbit c ha hn⟩

end NamedSpoke
namespace Nomination

include h in
theorem reciprocal_basic18 (hp : N.role = .both) (hu : C.TicketUse N.x N.b N.y) :
    C.HasBasicSpoke N.demand ∧ N.flag = false := by
  have P := N.probe (.inl hp)
  obtain ⟨hf,hs,_⟩ := P.coincidence h hu
  have ht := triangle_mem G (N.use.single.adj h.feasible) (hs.adj h.feasible) hu.red.adj.symm
  exact ⟨⟨_,ht,_,_,hs,hu.red.out,by rw [book_sides,pair_comm]; rfl⟩,hf⟩

include h in
theorem ordinary18 (H : N.Conditional18 g p t e f)
    (ht : ∀ c, N.active c → ¬ act e f c → spin N.b N.y N.flag c)
    (hf : e ≠ g → ¬ C.HasBasicSpoke g) (r : Sym2 V) {X : C.MarkBuy}
    (hx : ∀ σ c, NamedSpoke.direct18 e f r g p c ⊆ X true σ c) :
    N.local18 X := by
  by_cases hu : C.TicketUse N.x N.b N.y
  case neg => exact .inl hu
  obtain ⟨hs,hflag⟩ := reciprocal_basic18 h H.role hu
  have he : e = g := by
    rw [H.demand] at hs
    exact by_contra fun hn => hf hn hs
  refine .inr (.inl ?_)
  intro σ c ha hy
  have hh : act e f c := by
    by_contra hn
    have hw := ht c ha hn
    rw [hflag] at hw
    unfold spin at hw
    simp only [Simultaneous,demand,Cut.same_mk] at hy
    cases h₁ : c N.b <;> cases h₂ : c N.a <;> cases h₃ : c N.y <;>
      simp [h₁,h₂,h₃] at hw hy
  have hp : act g p c := by rw [← H.demand,← H.base]; exact ha
  apply hx σ c
  rw [NamedSpoke.direct18,ite_eq_left hh,ite_eq_left ⟨he,hp⟩,he,H.demand]
  exact mem_singleton_self _

end Nomination
end
end Tuza.ColorPlan
