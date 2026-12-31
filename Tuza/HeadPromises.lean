import Tuza.SupplyBound
import Tuza.DuoRoutedExtension
import Tuza.DuoLeanBound

/-! # Granting protection on heads at the opposite end -/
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

variable {d p q l m a : Sym2 V}




def offSite (T : Edges V) := ∃ j ∈ X.givers, X.Gives j T

def promised (i : Fin (singleCount F)) (T : Edges V) :=
  ¬X.ToRegular i T ∧ X.offSite T

variable (v : Bool)

def HeadPaid (v : Bool) (i : Fin (singleCount F)) (z : ℝ) :=
  ∃ (R : C.TicketSite (X.entry i)) (Q : JointDraw V → X.Orders)
    (A : JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    (𝔼 w, X.ClaimCost P Q A w) + R.netFee ≤ z ∧
      (∀ w b σ c s T e k, C.Incidence (X.entry i) T e k →
        ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (A w s b σ c) →
        (v = true ∧ b = true ∧ X.offSite T) ∨ C.BasicClaim b T ∨ R.Due T b c ∨
          (X.fulfills i T (Q w) b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
            if X.Near D i T then b = false ∨ ¬X.Delegates D (L w) i T else X.grants i T b s))) ∧
      (∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)

variable {z y : ℝ}

theorem paid_mark (A : X.MarkClaim K P D L i y) (hy : y ≤ z) :
    X.HeadPaid K P D L v i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := A
  exact ⟨R,Q,A,(add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr R.net_le)).trans (hq.trans hy),
    fun w b σ c s T e k I hd hn hh => .inr (hA w b σ c s T e k I hd hn hh),hR⟩


theorem paid_net (A : X.NetClaim K P D L (fun _ _ _ _ _ _ => False) i z) :
    X.HeadPaid K P D L v i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := A
  refine ⟨R,Q,A,hq,?_,hR⟩
  intro w b σ c s T e k I hd hn hh
  exact .inr (((hA w).2 b σ c s T e k I hd hn hh).resolve_left (by rintro ⟨_,_,hf⟩; exact hf))


theorem paid_free {p : ℝ} (H : X.HeadPaid K P D L false i p) (M : Contract C)
    (hm : ∀ w s b c T, ¬M i w s b c T) : X.NetClaim K P D L M i p := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := H
  refine ⟨R,Q,A,hq,?_,hR⟩
  intro w
  refine ⟨fun _ _ _ _ _ h => False.elim (hm _ _ _ _ _ h),?_⟩
  intro b σ c s T e k I hd hn hh
  exact (hA w b σ c s T e k I hd hn hh).imp_left (fun h => False.elim (Bool.false_ne_true h.1))

def promiseGate (i : Fin (singleCount F)) (T : Edges V) : Gate (ContactIndex V) :=
  if X.promised i T then (if v then lightGate else noneAllowed _)
  else X.outerGate D i T

theorem promise_gain (i : Fin (singleCount F)) (T : Edges V) :
    (if X.promised i T then (if v then 9 else 0) else 11/2 : ℚ) ≤
      units (X.promiseGate D v i T)/8 - X.designationFee i T true := by
  by_cases hp : X.promised i T
  · cases v <;> norm_num [promiseGate,hp,designationFee,hp.1,units_light,units_none]
  simpa [promiseGate,hp] using X.outer_gain D i T


include h in
theorem promise_use {w : JointDraw V} {b : Bool} {s : Draw (ContactIndex V)} {Q : X.Orders}
    (I : C.Incidence (X.entry i) T e k) (hp : SinglePartner F (X.entry i) T)
    (ht : OpenTriad G F T) (hf : X.fulfills i T Q b) (hg : X.promiseGate D v i T b s) :
    (v = true ∧ b = true ∧ X.offSite T) ∨ C.BasicClaim b T ∨
      (X.fulfills i T Q b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
        if X.Near D i T then b = false ∨ ¬X.Delegates D (L w) i T else X.grants i T b s)) := by
  rw [promiseGate] at hg
  split at hg
  · rename_i hh
    cases v
    · exact False.elim hg
    exact .inl ⟨rfl,hg,hh.2⟩
  rename_i hn
  by_cases hx : X.ToRegular i T
  · exact .inr (.inr ⟨hf,fun hh => False.elim (hh hx)⟩)
  rcases X.outer_obligation h D L (Q := Q) (w := w) (s := s) I hp
    (.inl ⟨⟨hf,hg⟩,ht⟩) with ⟨rfl,j,J⟩|H
  · rcases X.assist_opposite (E := ∅) rfl J with (⟨a,ha,_⟩|⟨_,hh⟩)|H
    · exact False.elim (notMem_empty _ ha)
    · exact False.elim (hn ⟨hx,hh⟩)
    exact .inr (.inl H)
  exact .inr (.inr H)

end
end Tuza.ColorPlan.RegularIndex
