import Tuza.DuoDifferent

/-! # A conditional option on a short spoke and the remaining single request (§21) -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}


theorem sole_exterior (hs : {S} ∈ F) (he : e ∈ S)
    (hc : (C.exteriorBases e).card = 1) : ∃ a, C.ExteriorOption e a := by
  rw [← card_exteriorOptions hs he] at hc
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (C.exteriorOptions e).card by omega)
  exact ⟨a,mem_exteriorOptions.mp ha⟩

theorem sole_option (hc : (C.exteriorBases e).card = 1)
    (H : C.ExteriorOption e r) (ht : {e,p,r} ∈ triangles G) (hu : T ∈ C.exteriorBases e) :
    T = {e,p,r} := by
  obtain ⟨a,d,hc',hu'⟩ := H.triangle
  obtain rfl := partner_of_same_red hu' ht
  exact card_le_one.mp hc.le _ hu _ (mem_exteriorBases.mpr
    ⟨C.mem_baseTriangles.mpr ⟨ht,_,_,_,hc',.inl H.1,rfl⟩,_,by simp,H.1⟩)

theorem NamedSpoke.primary (A : C.NamedSpoke f p s) : C.Primary f p s :=
  ⟨A.triangle,A.partner.nonbase,A.red⟩

theorem named_old (hs : {S} ∈ F) (he : e ∈ S) (B : C.BasicSpoke e T)
    (J : C.OneBasic e r) : ∃ p, C.NamedSpoke e p r ∧ T = {e,p,r} := by
  obtain ⟨ht,p,t,hp,hr,rfl⟩ := B
  obtain rfl := J.iff.mp (show C.BasicKey e t from ⟨hr,p,hp.nonbase,ht⟩)
  exact ⟨_,⟨⟨_,hs,he⟩,hp,hr,ht⟩,rfl⟩

namespace ShortDuo
variable (D : C.ShortDuo S e f g r s) (K : C.BlockKit)
include D h

theorem conditional_pay (hg : C.fullTriangles g = ∅) (A : C.OnlySingles S e)
    (B : C.NamedSpoke f p s) (Z : (V → Bool) → Edges V) (hl : Cut.Reads 21 Z)
    (hb : ∀ c, act f p c → ¬Disjoint ({f,p,s} : Edges V) (Z c))
    (hu : C.exteriorBases e ∪ C.exteriorBases f ⊆ U)
    (hv : ∀ T ∈ U, C.ConditionalUser S T f p)
    (hZ : ∀ σ c T k a, C.Incidence S T k a → T ∈ U →
      ¬K.secured true σ c T → act f p c → ¬Disjoint T (Z c))
    (hz : U.card * 5 + 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 33) : K.DuoOutcome S := by
  obtain ⟨q,Q⟩ := D.first.basic.primary
  obtain ⟨R,hr,hq,hd⟩ := conditional_site h.feasible D.single hv
  refine .one (o := .standard) (T := {e,q,r})
    ⟨⟨e,D.left,Q.basic,.inl (by decide +kernel)⟩,A _ Q.basic⟩
    (BlockKit.DuoPlan.make (D.empty_tail h K hg).home_at R hr Z hl ?_ ?_)
  · intro σ c T k a I _ hn hh
    have hU (ht : T ∈ U) : R.Due T true c :=
      hd K σ c T ht hn (fun ha => hZ σ c T k a I ht hn ha hh)
    have hk := I.2.2.1
    rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · rcases D.duo_old h.feasible I hn Q with he|he
      · exact .inr ⟨rfl,he⟩
      exact .inl (hU (hu (mem_union_left _ he)))
    · rcases D.swap.duo_old h.feasible I hn B.primary with rfl|he
      · exact False.elim (hb c (BlockKit.unpaid_act hn I.2.2.2.1 B.primary.trial.blue) hh)
      exact .inl (hU (hu (mem_union_right _ he)))
    exact False.elim (notMem_empty _ (hg ▸ I.full))
  rw [hq,Offer.menu.1]
  linarith only [hz]

theorem conditional_left (A : C.OnlySingles S e) (B : C.NamedSpoke f p s)
    (H : C.ExteriorOption e s) (ht : {e,m,s} ∈ triangles G) :
    C.ConditionalUser S {e,m,s} f p :=
  B.conditional h.feasible D.single D.right D.left H ht (.inr rfl)
    (fun _ hT => B.primary.singleton D.swap.count_first hT.basic)
    (fun _ => A.free h.feasible D.single D.left)

theorem conditional_right (B : C.NamedSpoke f p s)
    (H : C.ExteriorOption f b) (ht : {f,m,b} ∈ triangles G) :
    C.ConditionalUser S {f,m,b} f p :=
  B.conditional h.feasible D.single D.right D.right H ht (.inl rfl)
    (fun _ hT => B.primary.singleton D.swap.count_first hT.basic) (fun h => (h rfl).elim)

end ShortDuo
end
end Tuza.ColorPlan
