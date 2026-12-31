import Tuza.Draft18Ordinary

/-! # The U purchase survives simultaneous switches

This is the original Section 15 short payment. It belongs in the
same register as the two-branch pair of Section 17. -/
namespace Tuza.ColorPlan.NamedSpoke
open Finset Sym2 Tickets
open Tuza.Requests (act Hits)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S : Finset (Sym2 V)} {e f r g p t : Sym2 V}
    (h : IsOptimal (triangles G) F)
    (A : C.NamedSpoke e f r)

include A h in
theorem site18 (hs : {S} ∈ F) (he : e ∈ S) (hg : g ∈ S)
    (H : C.ExteriorOption g t) (ht : {g,p,t} ∈ triangles G) (either : e = g ∨ r = t)
    (sole : ∀ T, C.BasicSpoke e T → T = {e,f,r})
    (free : e ≠ g → ¬ C.HasBasicSpoke g) :
    ∃ P : C.TicketSite S, P.fee = 15/2 ∧
      (∀ j, (P.request j).Conditional18 g p t e f) ∧
      (∃ j, (P.request j).Conditional18 g p t e f) ∧
      ∀ X : C.MarkBuy, (∀ σ c, direct18 e f r g p c ⊆ X true σ c) →
        ∀ j, (P.request j).local18 X := by
  obtain ⟨N,hn,hc⟩ := A.nomination18 hs he hg H ht either sole free h.feasible
  let P : C.TicketSite S := ⟨hs,{N.contact},fun _ => N,
    fun i => (mem_singleton.mp i.property).symm,fun _ => by rw [hn.demand]; exact hg,
    fun _ _ _ _ _ => rfl⟩
  refine ⟨P,?_,fun _ => hn,⟨⟨_,mem_singleton_self _⟩,hn⟩,?_⟩
  · simp [TicketSite.fee,P,hn.role,TicketRole.rate]
  exact fun _ hx _ => Nomination.ordinary18 h hn hc free r hx

include A in
theorem comparison18 {net : ℝ} (hn : net ≤ 99/2) (g p : Sym2 V) :
    C.tallyWeight (tally18 C e f r g p) + 15/2 + net ≤ 86 := by
  rw [A.price18]
  linarith only [hn]

variable {J : Type*} [Fintype J] {j : J}
    {R : C.TicketSheet J} {U : R.Reserve}
    {ι : Type*} [Fintype ι] {L : R.Assembly ι}
    {X Y : C.MarkBuy} {a q : C.MarkTally} {m : ℕ} {n : ℝ}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool}

include A in
theorem cover18 (Z : L.Settled18 h U X a m n Y q)
    (hd : R.Separate) (hr : (R.row j).Conditional18 g p t e f)
    (either : e = g ∨ r = t)
    (hx : direct18 e f r g p c ⊆ X b σ c) :
    (act e f c → Hits (Y b σ c) {e,f,r}) ∧
    (act g p c → Hits (Y b σ c) {g,p,t}) := by
  by_cases ha : act e f c
  case neg => exact ⟨fun hh => (ha hh).elim,fun hh => hr.cover Z hh ha⟩
  by_cases hj : e = g ∧ act g p c
  · have he : e ∈ X b σ c := hx (by rw [direct18,ite_eq_left ha,ite_eq_left hj]; simp)
    refine ⟨fun _ => not_disjoint_iff.mp (mt (fun h => h.symm)
      (Z.basic18 A.basic (mem_insert_self _ _) he)),fun _ => hr.retain Z hd ?_⟩
    rw [← hj.1]
    exact he
  have he : r ∈ X b σ c := hx (by rw [direct18,ite_eq_left ha,ite_eq_right hj]; simp)
  refine ⟨fun _ => not_disjoint_iff.mp (mt (fun h => h.symm)
    (Z.red18 (T := {e,f,r}) A.red (by simp) he)),?_⟩
  intro hp
  have hrt := either.resolve_left (fun h => hj ⟨h,hp⟩)
  exact not_disjoint_iff.mp (mt (fun h => h.symm)
    (Z.red18 (T := {g,p,t}) A.red (by simp [hrt]) he))

end
end Tuza.ColorPlan.NamedSpoke
