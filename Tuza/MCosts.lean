import Tuza.MGrants

/-! # Conditional costs of long M designations (§14)
A common auxiliary draw can decide both long permissions. It is
independent of the vertex bits. No independence between the two
permissions themselves is assumed. -/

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


variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [DecidableEq I]
    {U Z : Finset (Sym2 V)} {α β γ : ℚ}

def HeadSaving (A : Ω → Gate I) (fee : ℚ) :=
  4 ≤ (𝔼 w, units (onHeads (A w)))/8 - fee

def selectHead (I : Type*) (p : Ω → Prop) (w : Ω) : Gate I := fun _ _ => p w

omit [Nonempty Ω] in
theorem selection_units (I : Type*) [Fintype I] [DecidableEq I] (p : Ω → Prop) :
    (𝔼 w, units (onHeads (selectHead I p w))) = 72 * 𝔼 w, bit (p w) := by
  rw [mul_expect]
  refine expect_congr rfl fun w _ => ?_
  rw [units,branches (fun b => 𝔼 a, bit (onHeads (selectHead I p w) b a))]
  simp [onHeads,selectHead]

omit [Nonempty Ω] in
theorem selection_saves (I : Type*) [Fintype I] [DecidableEq I]
    (p : Ω → Prop) (hp : 1/2 ≤ 𝔼 w, bit (p w)) :
    HeadSaving (selectHead I p) 0 := by
  rw [HeadSaving,selection_units]
  linarith only [hp]

theorem full_saves (I Ω : Type*) [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
    (hf : α ≤ 5) : HeadSaving (selectHead I (fun _ : Ω => True)) α := by
  rw [HeadSaving,selection_units]
  simp only [bit,↓reduceIte,Fintype.expect_const]
  linarith only [hf]

namespace MPermission
variable (D : C.MPermission S T f g t)
include D

theorem order_saves (I : Type*) [Fintype I] [DecidableEq I] :
    HeadSaving (selectHead I (ThirdGrowth.before S T)) 0 :=
  selection_saves I _ D.priority.1.ge

theorem request_saves (I : Type*) [Fintype I] [DecidableEq I] :
    HeadSaving (selectHead I (ThirdGrowth.part f g t 44 (by decide))) 0 :=
  selection_saves I _ D.request.1

theorem page_saves (B : C.KMember T g e m p r i)
    (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)
    (I : Type*) [Fintype I] [DecidableEq I] :
    HeadSaving (selectHead I (fun σ => ¬shortPage i p σ)) 0 :=
  selection_saves I _ (D.page X P K _ _ _ _ _ B).1.ge

end MPermission

namespace PatternM
variable (D : C.PatternM S T U W Z e r)
    (H : Ω → Consent I V) (A B L : Ω → Gate I)
include h D

theorem conditional_cost
    (ha : ∀ w b s, A w b s → SinglePartner F S T ∧ H w T b s)
    (hb : ∀ w s, B w true s → H w W true s)
    (hl : ∀ w s, L w true s → SinglePartner F S Z ∧ H w Z true s)
    (gain : 13/2 ≤ ((𝔼 w, units (A w)) + (𝔼 w, units (onHeads (B w))) +
      (𝔼 w, units (onHeads (L w))))/8 - α - β - γ) :
    ∃ M : Ω → Purchase I V,
      (𝔼 w, Tuza.Requests.bill (M w)) + α + β + γ ≤ 86 ∧
      ∀ w (K : C.BlockKit) coin σ c s T e k, C.Incidence S T e k → ¬ K.secured coin σ c T →
        Disjoint T (M w coin s c) → SinglePartner F S T ∧ H w T coin s := by
  let gainAt (w : Ω) := (units (A w) + units (onHeads (B w)) + units (onHeads (L w)))/8
  have facts (w) := D.pay h (H w) (A w) (B w) (L w) (gainAt w - 13/2) 0 0
    (ha w) (hb w) (hl w) (by unfold gainAt; linarith)
  unfold WithConsent at facts
  choose M hM hm using facts
  refine ⟨M,?_,hm⟩
  have hh := expect_le_expect (s := univ) fun w _ => hM w
  simp only [gainAt,expect_sub_distrib,expect_add_distrib,div_eq_mul_inv,← expect_mul,
    Fintype.expect_const] at hh
  linarith only [hh,gain]

theorem two_long (hp : SinglePartner F S Z)
    (hb : ∀ w s, B w true s → H w W true s) (hl : ∀ w s, L w true s → H w Z true s)
    (hB : HeadSaving B β) (hL : HeadSaving L γ) :
    ∃ M : Ω → Purchase I V,
      (𝔼 w, Tuza.Requests.bill (M w)) + 0 + β + γ ≤ 86 ∧
      ∀ w (K : C.BlockKit) coin σ c s T e k, C.Incidence S T e k → ¬ K.secured coin σ c T →
        Disjoint T (M w coin s c) → SinglePartner F S T ∧ H w T coin s := by
  apply D.conditional_cost h H (fun _ => noneAllowed I) B L (fun _ _ _ h => False.elim h)
    hb (fun w s hh => ⟨hp,hl w s hh⟩)
  simp only [units_none,Fintype.expect_const]
  unfold HeadSaving at hB hL
  linarith only [hB,hL]

theorem one_long (hp : SinglePartner F S T)
    (ha : ∀ w b s, A w b s → H w T b s) (hb : ∀ w s, B w true s → H w W true s)
    (hA : 11/2 ≤ (𝔼 w, units (A w))/8 - α) (hB : HeadSaving B β) :
    ∃ M : Ω → Purchase I V,
      (𝔼 w, Tuza.Requests.bill (M w)) + α + β + 0 ≤ 86 ∧
      ∀ w (K : C.BlockKit) coin σ c s T e k, C.Incidence S T e k → ¬ K.secured coin σ c T →
        Disjoint T (M w coin s c) → SinglePartner F S T ∧ H w T coin s := by
  apply D.conditional_cost h H A B (fun _ => noneAllowed I)
    (fun w b s hh => ⟨hp,ha w b s hh⟩) hb (fun _ _ hh => False.elim hh)
  rw [Fintype.expect_const]
  unfold HeadSaving at hB
  linarith only [hA,hB,units_nonneg (onHeads (noneAllowed I))]

end PatternM
end
end Tuza.ColorPlan
