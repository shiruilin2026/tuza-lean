import Tuza.UnsharedShort

/-! # A uniform 97.5-unit cap and the actual savings needed to eliminate any remaining U site -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

def GiantLong (i : Fin (singleCount F)) (f : Sym2 V) :=
  ∃ g m r a j' p b d t, C.Giant (X.entry i) f g m a r j' ∧
    C.SideBase (X.entry i) f p b d t ∧ t ∉ extended G F ∧ (p = g ∨ p = m ∧ t = r) ∧
    ∀ e ∈ X.entry i, e ≠ f → ∀ T ∈ C.fullTriangles e, T = {g,a,r} ∨ T = {p,b,t}

theorem giant_long (hr : X.GiantResidual i) : ∃ f, X.GiantLong i f := by
  obtain ⟨f,g,m,r,a,j',p,b,d,t,A,E,J,ho,hh,_⟩ := hr
  refine ⟨_,_,_,_,_,_,_,_,_,_,E,J,ho,hh.imp (fun h => h.1) (fun h => ⟨h.1,h.2.1⟩),?_⟩
  intro e hu hne T ht
  rw [E.face,mem_insert,mem_insert,mem_singleton] at hu
  rcases hh with ⟨hpg,he,hg⟩|⟨hpm,htr,hm,hg,_⟩
  · subst p
    rcases hu.resolve_left hne with rfl|rfl
    · simpa only [hg,mem_insert,mem_singleton] using ht
    exact False.elim (notMem_empty _ (he ▸ ht))
  subst p t
  rcases hu.resolve_left hne with rfl|rfl
  · exact .inl (mem_singleton.mp (hg ▸ ht))
  exact .inr (mem_singleton.mp (hm ▸ ht))

include h hi

theorem giant_dynamic (H : X.GiantLong i f) (Q : X.Orders) {z : ℝ}
    (hz : 79/2 + X.totalOrders P Q + (↑(X.needLong D L Q i f) : ℝ) ≤ z) :
    X.MarkClaim K P D L i z := by
  obtain ⟨g,m,r,a,j',p,b,d,t,E,J,ho,hp,hl⟩ := H
  obtain ⟨R,Y,hr,hprice,hY⟩ := E.short_receipt h J ho K hp hl
  have hc : X.AllowedHeads i (C.basicTriangles f) := by
    refine X.basic_guarded h rfl E.first ?_
    intro U e k W hk hd
    exact E.guard_addition h hi W hk hd J.edge J.other (J.exterior ho)
  refine X.claim_mark K P _ _ (X.finish_bill K P D L R hr.safe Y
    (X.dynamic_list h K P D L Q E.first (fun _ ht => E.single_partner h ht) hc)
    (fun coin σ c T e k I _ => hY coin σ c T e k I) ?_)
  have hp' := (Rat.cast_le (K := ℝ)).mpr hprice
  push_cast at hp'
  linarith only [hp',hz]

theorem giant_uniform (H : X.GiantResidual i) : X.MarkClaim K P D L i (195/2) := by
  obtain ⟨f,hf⟩ := X.giant_long H
  refine X.giant_dynamic h hi K P D L hf X.noRequests ?_
  rw [X.no_orders]
  have hp := (Rat.cast_le (K := ℝ)).mpr (X.need_cap D L X.noRequests i f)
  push_cast at hp
  linarith only [hp]

theorem giant_shortfall (hu : i ∈ X.claimPending) (H : X.GiantResidual i) :
    ∃ f, X.GiantLong i f ∧ ∃ (P : X.Plans) (L : C.KLabels X.shortMembers),
      ∀ Q, 93/2 < X.totalOrders P Q +
         (↑(X.needLong X.paidSitesAll (X.selectedRule L) Q i f) : ℝ) := by
  obtain ⟨f,hf⟩ := X.giant_long H
  refine ⟨f,hf,?_⟩
  by_contra hn
  apply (mem_filter.mp hu).2
  intro K P L
  push Not at hn
  obtain ⟨Q,hq⟩ := hn P L
  exact X.giant_dynamic h hi K P _ _ hf Q (by linarith only [hq])

end
end Tuza.ColorPlan.RegularIndex
