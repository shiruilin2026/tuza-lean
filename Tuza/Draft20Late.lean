import Tuza.Draft20Route
import Tuza.Draft20Cost

/-! # §§15–22. The protection duties still owed by the later rows

A remaining single can use a ticket or a regular order. A contact at
another already paid single can be ignored only when that end retains
responsibility and has not assigned it here on the current draw. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (L : C.KLabels X.shortMembers)

variable (U : Supply F)
variable {w : JointDraw V} {s : Coin V} {A : C.MarkBuy} {Q R : X.Orders} {Y : Coin V → C.MarkBuy}
    {b : Bool} {σ : C.B → Fin 3} {c : V → Bool}

variable (N : ∀ i, C.TicketSite (X.entry i))


def due (w : JointDraw V) (s : Coin V) (j : Fin (singleCount F)) (T : Edges V) (b : Bool) :=
  incoming X L U w s j T b ∨ (¬C.Dispensable (X.entry j) T ∧
    ¬∃ i ∈ X.outsideSites, i ∉ late X ∧ i ≠ j ∧ (i ∈ team X → ¬C.Dispensable (X.entry i) T) ∧
      ∃ e k, C.Incidence (X.entry i) T e k)

def serves (w : JointDraw V) (s : Coin V) (B : C.MarkBuy) (M : X.Orders) :=
  ∀ b σ c, ∀ j ∈ late X, ∀ T e k, C.Incidence (X.entry j) T e k →
    due X L U w s j T b → ¬K.secured b σ c T → Disjoint T (B b σ c) →
    X.claimList (late X) N b c T ∨ (X.ToRegular j T ∧ X.fulfills j T M b)

include h hi in
theorem all_routes {B E : C.MarkBuy} {M : X.Orders}
    (he : ∀ b σ c, ∀ i ∈ X.further, i ∉ X.unsettled →
        ∀ T e k, C.Incidence (X.entry i) T e k → ¬K.secured b σ c T → ¬Disjoint T (E b σ c))
    (hd : Boundary X (early X) (supply X L U w) Q Y)
    (ht : X.TeamRoute K X.mainGroup (X.allRule L w) A R)
    (hp : Honors K A (X.claimList (late X) N))
    (hb : serves X K L U N w s B M) :
    X.Complementary22 K (merge X (merge X Q R) M)
      (fun b σ c => E b σ c ∪ Y s b σ c ∪ A b σ c ∪ B b σ c)
      (fun i _ _ => i ∈ X.unsettled) := by
  intro b σ c i hf T e k I hI hn hdis
  obtain ⟨heyA,hB⟩ := disjoint_union_right.mp hdis
  obtain ⟨hey,hA⟩ := disjoint_union_right.mp heyA
  obtain ⟨hE,hY⟩ := disjoint_union_right.mp hey
  have hu : i ∈ X.unsettled := by_contra fun hm => he b σ c i hf hm T e k I hn hE
  have hP : basicHonored K A := fun σ c T hm => hp false σ c T (.inl hm)
  have hm {j f r} (hj : j ∈ late X) (J : C.Incidence (X.entry j) T f r)
      (hd' : due X L U w s j T b) : X.ToRegular j T ∧ X.fulfills j T M b :=
    (hb b σ c j hj T f r J hd' hn hB).resolve_left (fun hx => hp b σ c T hx hn hA)
  by_cases hF : i ∈ first X
  · rcases fromFirst X h hi K L U hd ht hP hF I (fun _ => hI) hn hY hA with hr|⟨j,hj,hj',hne,⟨f,r,J⟩,ha⟩
    · exact .inl ⟨hr.1,X.fulfill_lift (B := fun b : Bool => if b then merge X Q R else M)
        true hr.2⟩
    by_cases hu' : j ∈ X.unsettled
    · have nr := X.no_partner_regular h J (X.further_outside hf) hne.symm (X.incident_meets I)
      exact (nr (hm (off X hj' hu') J (.inl ha)).1).elim
    exact .inr ⟨hu,j,hj,hne.symm,hu',fun d => hu' (disp_unsettled X h hi J d),f,r,J⟩
  by_cases hex : ∃ j ∈ X.outsideSites, j ∉ late X ∧ j ≠ i ∧
      (j ∈ team X → ¬C.Dispensable (X.entry j) T) ∧ ∃ f r, C.Incidence (X.entry j) T f r
  · obtain ⟨j,hj,ho,hne,hJ,f,r,J⟩ := hex
    by_cases hf' : j ∈ first X
    · rcases fromFirst X h hi K L U hd ht hP hf' J hJ hn hY hA with
        hr|⟨a,_,_,hne',⟨g,t,H⟩,ha⟩
      · exact (X.no_partner_regular h J (X.further_outside hf) hne.symm (X.incident_meets I) hr.1).elim
      have heq := X.other_unique h J (X.incident_meets H) hne' (X.incident_meets I) hne.symm
      have hr := hm (off X hF hu) I (.inl (heq ▸ ha))
      exact .inl ⟨hr.1,X.fulfill_lift (B := fun b : Bool => if b then merge X Q R else M) false hr.2⟩
    have hu' : j ∉ X.unsettled := fun hu => ho (off X hf' hu)
    exact .inr ⟨hu,j,hj,hne.symm,hu',fun d => hu' (disp_unsettled X h hi J d),f,r,J⟩
  have hr := hm (off X hF hu) I (.inr ⟨hI,hex⟩)
  exact .inl ⟨hr.1,X.fulfill_lift (B := fun b : Bool => if b then merge X Q R else M) false hr.2⟩

end Draft14
end
end Tuza.ColorPlan.RegularIndex
