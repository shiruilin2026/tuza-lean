import Tuza.MultipleScale

/-! # Size and payment conditions imposed on a remaining multiple-addition list -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

open MultipleLengths

variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hs : X.ScarceOpposite i)
    (ho : C.exteriorBases s(v,x) = ∅) (hn : (C.fullTriangles s(v,x)).card ≤ 3)

include he A hg hs ho hn h hinj

theorem multiple_short_list (hc :
    (C.exteriorBases s(u,x)).card ≤ 1 ∨
    (C.exteriorBases s(u,x)).card ≤ 2 ∧
      ((C.fullTriangles s(u,x)).card ≤ 4 ∨
       ∃ p r, C.Primary s(u,x) p r ∧ C.OrdinarySpoke p)) :
    X.MarkClaim K P D L i 86 := by
  apply X.dual_charge h hinj K P D L he A hg hs ho hn
  intro T R _ _
  have hpair := X.outer_cap D i T R
  have ha : lengthPrice C s(u,x) ≤ 22 := by
    unfold lengthPrice
    linarith only [Credits.halfPow_nonneg (C.fullTriangles s(u,x)).card]
  rcases hc with hy|⟨hy,hf|⟨p,r,B,hb⟩⟩
  · left
    have hh : rate (1 + (C.exteriorBases s(u,x)).card) ≤ 3/8 :=
      (duo_rate (b := 2) (by omega)).trans (by decide +kernel)
    linarith only [ha,hh,hpair]
  · left
    have hh : rate (1 + (C.exteriorBases s(u,x)).card) ≤ 7/16 :=
      (duo_rate (b := 3) (by omega)).trans (by decide +kernel)
    have hl : lengthPrice C s(u,x) ≤ 165/8 := (length_cap C _ hf).trans (by decide +kernel)
    linarith only [hl,hh,hpair]
  refine .inr ⟨p,r,B,hb,?_⟩
  have hh : ((C.exteriorBases s(u,x)).card : ℚ) ≤ 2 := by exact_mod_cast hy
  linarith only [ha,hh,hpair]

theorem dual_deficit (hu : i ∈ X.claimPending) :
    ∃ T R, C.basicTriangles s(v,x) = {T,R} ∧ T ≠ R ∧
      86 < lengthPrice C s(u,x) + 11/2 + 72 * rate (1 + (C.exteriorBases s(u,x)).card) +
        X.outerPrice X.paidSitesAll i T R ∧
      (∀ p r, C.Primary s(u,x) p r → C.OrdinarySpoke p →
        86 < lengthPrice C s(u,x) + 11/2 + 18 + (C.exteriorBases s(u,x)).card * (5:ℚ) +
          X.outerPrice X.paidSitesAll i T R) := by
  by_contra hh
  apply (mem_filter.mp hu).2
  intro K P L
  apply X.dual_charge h hinj K P _ _ he A hg hs ho hn
  intro T R hTR hne
  by_cases hm : 86 < lengthPrice C s(u,x) + 11/2 + 72 * rate (1 + (C.exteriorBases s(u,x)).card) +
      X.outerPrice X.paidSitesAll i T R
  case neg => exact .inl (le_of_not_gt hm)
  have hv := not_and.mp (fun hq => hh ⟨_,_,hTR,hne,hq⟩) hm
  push Not at hv
  exact .inr hv

omit ho hn in
theorem multiple_few_pending (hu : i ∈ X.claimPending)
    (hb : 3 ≤ (C.baseTriangles s(u,x)).card) :
    C.baseTriangles s(v,x) = ∅ ∧ (C.fullTriangles s(v,x)).card = 3 ∧
    (C.basicTips u x ∪ C.basicTips v x).card = 2 ∧
    2 ≤ (C.exteriorBases s(u,x)).card ∧
    ((C.exteriorBases s(u,x)).card = 2 →
      5 ≤ (C.fullTriangles s(u,x)).card ∧ C.OnlySingles (tri u v x) s(u,x)) := by
  have ho : C.exteriorBases s(v,x) = ∅ := eq_empty_of_forall_notMem fun _ ht =>
    notMem_empty _ ((A.no_base h hinj hb) ▸ (mem_exteriorBases.mp ht).1)
  have hf := A.few hb
  have hno := (mem_filter.mp hu).2
  have hx := X.multiple_nonempty h hinj he A hg hu hs
  have hn := hf.2
  refine ⟨A.no_base h hinj hb,le_antisymm hn hx.2,hf.1,?_,?_⟩
  · by_contra! hy
    exact hno (fun K P L => X.multiple_short_list h hinj K P _ _ he A hg hs ho hn (.inl (by omega)))
  intro hh
  have hu' : ¬((C.fullTriangles s(u,x)).card ≤ 4 ∨
      ∃ p r, C.Primary s(u,x) p r ∧ C.OrdinarySpoke p) := by
    intro hc
    exact hno (fun K P L => X.multiple_short_list h hinj K P _ _ he A hg hs ho hn (.inr ⟨hh.le,hc⟩))
  rw [not_or] at hu'
  exact ⟨lt_of_not_ge hu'.1,(A.short_kind h).resolve_right hu'.2⟩

omit ho hn in
theorem multiple_low_pending (hu : i ∈ X.claimPending) (hb : (C.baseTriangles s(u,x)).card = 2)
    (hx : C.exteriorBases s(v,x) = ∅) : 4 ≤ (C.fullTriangles s(v,x)).card := by
  by_contra! hn
  have hh : C.fullTriangles s(u,x) ⊆ C.basicTriangles s(u,x) ∪ C.baseTriangles s(u,x) :=
    fun _ ht => mem_union.mpr (A.short_list ht)
  have hc := (card_le_card hh).trans (card_union_le _ _)
  rw [A.short,hb] at hc
  have hy := (A.counts h hinj).2.trans hb.le
  exact (mem_filter.mp hu).2 (fun K P L => X.multiple_short_list h hinj K P _ _
    he A hg hs hx (by omega) (.inr ⟨hy,.inl (by omega)⟩))

end RegularIndex
end
end Tuza.ColorPlan
