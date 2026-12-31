import Tuza.Sub18Witness

/-! # Which real graph incidences are replaced at the single-label receiver -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut Tuza.Requests
namespace RestrictedPair
variable {N L : C.Nomination} {Z : C.Short19Request}
    (P : RestrictedPair N L Z) (Y : C.ScarceTable) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs) (hr : Y.rate Z.dest = .C4)
    (U : C.MarkBuy) {K : C.BlockKit} {σ : C.B → Fin 3}
    {T : Edges V} {e k : Sym2 V}

def Needs (P : RestrictedPair N L Z) (U : C.MarkBuy) :=
  L.a = P.y → Substitution.Retained U N.a N.x P.y

def Protected (N L : C.Nomination) (Z : C.Short19Request) (Y : C.ScarceTable)
    (V' : C.MarkBuy) : Prop :=
  ∀ (K : C.BlockKit) b σ c,
    (¬ K.secured b σ c N.contact → ¬Disjoint N.contact (V' b σ c)) ∧
    (b = true → ¬K.secured b σ c L.contact → ¬Disjoint L.contact (V' b σ c)) ∧
    (¬ K.secured b σ c Z.contact → ¬Disjoint Z.contact (V' b σ c)) ∧
    ∀ T e k, C.Incidence Z.dest.val T e k → ¬K.secured b σ c T →
      Disjoint T (V' b σ c) → b = true ∧ e = Y.first Z.dest ∧
        C.BasicKey e k ∧ k ≠ Z.red

include h hi hr in
theorem missed (I : C.Incidence Z.dest.val T e k) (hn : ¬ K.secured b σ c T)
    (hd : Disjoint T (Y.keepC4 Z.dest b σ c)) (hk : k = Z.red) :
    b = true ∧ T = Z.contact := by
  obtain ⟨hb,he,hk'⟩ := Y.keep_miss h hi Z.dest hr I hn hd
  refine ⟨hb,?_⟩
  rw [← Z.edge h.feasible Y] at he
  subst e k
  obtain ⟨ht,_,_,_,a,_,t,_,hr',rfl⟩ := I
  obtain rfl := C.exterior_tag hr' hk'.1
  have hz := Z.joined.contact
  rw [insert_comm] at hz
  obtain rfl := partner_of_same_red ht hz
  exact insert_comm _ _ _

omit [DecidableEq V] [Fintype V] in
theorem hit {X T : Edges V} (H : Hits X T) : ¬ Disjoint T X := by
  obtain ⟨e,he,ht⟩ := H
  exact not_disjoint_iff.mpr ⟨e,ht,he⟩

include h hi hr
theorem protect (W : C.MarkBuy) (hw : ∀ b σ c,
    Duties (U b σ c ∪ W b σ c) N.b N.x N.a L.a Z.demand Z.other Z.red P.side b c
      (b = true)) :
    Protected N L Z Y (fun b σ c => U b σ c ∪ (W b σ c ∪ Y.keepC4 Z.dest b σ c)) := by
  intro K b σ c
  let X := U b σ c ∪ (W b σ c ∪ Y.keepC4 Z.dest b σ c)
  have h₁ : U b σ c ∪ W b σ c ⊆ X := union_subset_union (Subset.refl _) subset_union_left
  have h₂ : Y.keepC4 Z.dest b σ c ⊆ X := subset_union_right.trans subset_union_right
  have hs (hn : ¬K.secured b σ c Z.contact) (hd : Disjoint Z.contact X) : False := by
    have hb := (missed Y h hi hr (Z.opposite h.feasible) hn (hd.mono_right h₂) rfl).1
    have H := BlockKit.unpaid_act (e := Z.demand) (f := Z.other) (r := Z.red)
      hn (C.single_edge_blue h.feasible Z.joined.left Z.joined.first)
        (C.single_edge_blue h.feasible Z.joined.right Z.joined.second)
    exact hit ((hw b σ c).2.2 hb H) (hd.mono_right h₁)
  refine ⟨?_,?_,hs,?_⟩
  · exact fun hn hd => hit ((hw b σ c).1 (N.activated h.feasible hn)) (hd.mono_right h₁)
  · intro hb hn hd
    rw [P.triangle] at hd
    exact hit ((hw b σ c).2.1 hb (P.activated c (L.activated h.feasible hn))) (hd.mono_right h₁)
  intro T e k I hn hd
  obtain ⟨hb,he,hk⟩ := Y.keep_miss h hi Z.dest hr I hn (hd.mono_right h₂)
  refine ⟨hb,he,hk,?_⟩
  intro heq
  obtain ⟨_,rfl⟩ := missed Y h hi hr I hn (hd.mono_right h₂) heq
  exact hs hn hd

end RestrictedPair

end
end Tuza.ColorPlan

