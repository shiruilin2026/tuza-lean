import Tuza.Draft20Fixed
import Tuza.Draft20Partition

/-! # §§14, 15, 20. No circular referrals between the ordinary rows and the team

Only a basic contact can be sent by the ordinary rows. On tails
a dispensable opposite end is covered by the basic claim. On heads,
the long M list only uses the draws on which the team does not delegate.
-/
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


def first := early X ∪ team X

def supply (w : JointDraw V) : Supply F := fun i T =>
  if X.Near X.mainGroup i T then permitTeam X L w i T else U i T

include h in
theorem supply_ok (hu : Sufficient X (early X) U) : MeanSupply X (early X) (supply X L U) := by
  intro i hm hp e A T ht hn h₁ h₂
  by_cases hh : X.Near X.mainGroup i T
  · simp only [supply,ite_eq_left hh]
    exact mean_team X h L i hm hp e A T ht hn h₁ h₂
  simp only [supply,ite_eq_right hh,Fintype.expect_const]
  exact hu i hm hp e A T ht hn h₁ h₂

theorem early_sub (hm : i ∈ early X) : i ∈ X.outsideSites :=
  X.further_outside (mem_filter.mp (early_out X hm)).1

theorem off (hm : i ∉ first X) (hu : i ∈ X.unsettled) : i ∈ late X := by
  have ht : i ∉ team X := fun hi => hm (mem_union_right _ hi)
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu,fun hi =>
    hm (mem_union_left _ (mem_sdiff.mpr ⟨hi,ht⟩))⟩,ht⟩

def basicHonored (A : C.MarkBuy) :=
  ∀ σ c T, C.BasicClaim false T → ¬K.secured false σ c T → ¬Disjoint T (A false σ c)

def incoming (w : JointDraw V) (s : Coin V) (j : Fin (singleCount F)) (T : Edges V) (b : Bool) :=
  (b = true ∧ X.Delegates X.mainGroup (X.allRule L w) j T ∧ ¬C.Dispensable (X.entry j) T) ∨
  (OpenTriad G F T ∧ ∃ i ∈ early X, i ≠ j ∧ ¬Disjoint T (X.entry i) ∧
    turn X (supply X L U w) i T b s)

def leftOver (w : JointDraw V) (s : Coin V) (i : Fin (singleCount F)) (T : Edges V) (b : Bool) :=
  ∃ j ∈ X.outsideSites, j ∉ first X ∧ j ≠ i ∧ (∃ f r, C.Incidence (X.entry j) T f r) ∧
    incoming X L U w s j T b

include h hi in
theorem fromEarly (hd : Boundary X (early X) (supply X L U w) Q Y)
    (ht : X.TeamRoute K X.mainGroup (X.allRule L w) A R) (hp : basicHonored K A)
    (hm : i ∈ early X) (I : C.Incidence (X.entry i) T e k)
    (hn : ¬ K.secured b σ c T) (hy : Disjoint T (Y s b σ c)) (ha : Disjoint T (A b σ c)) :
    (X.ToRegular i T ∧ X.fulfills i T Q b) ∨ leftOver X L U w s i T b := by
  rcases hd s K b σ c i hm T e k I hn hy with hr|⟨ho,j,hj,hout,hne,⟨f,J⟩,hturn⟩
  · exact .inl hr
  refine .inr ⟨j,hj,?_,hne,⟨f,k,J⟩,.inr ⟨ho,i,hm,hne.symm,X.incident_meets I,hturn⟩⟩
  intro hf
  have main := (in_team X).mp ((mem_union.mp hf).resolve_left hout)
  have hnd : ¬C.Dispensable (X.entry j) T := by
    intro hd
    rcases hturn with rfl|⟨_,_,g,M,hg⟩
    · exact hp σ c T (basic_paid X h hi main J hd ho) hn ha
    exact X.M_indispensable h hi M hg ⟨j,hj,hne,X.incident_meets J,hd⟩
  rcases team_external X h hi K ht main J hnd hn ha with hr|⟨rfl,l,_,_,hl,_,hl',g,r,H⟩
  · exact X.no_partner_regular h J (early_sub X hm) hne.symm (X.incident_meets I) hr.1
  have he := X.other_unique h J (X.incident_meets H) hl (X.incident_meets I) hne.symm
  subst l
  have hx : X.Near X.mainGroup i T := ⟨j,hne,main,X.incident_meets J⟩
  have hu := (hturn.resolve_left (by decide)).2.1
  rw [supply,ite_eq_left hx] at hu
  exact hu hl'

include h hi in
theorem fromFirst (hd : Boundary X (early X) (supply X L U w) Q Y)
    (ht : X.TeamRoute K X.mainGroup (X.allRule L w) A R) (hp : basicHonored K A)
    (hm : i ∈ first X) (I : C.Incidence (X.entry i) T e k)
    (hI : i ∈ team X → ¬C.Dispensable (X.entry i) T)
    (hn : ¬ K.secured b σ c T) (hy : Disjoint T (Y s b σ c)) (ha : Disjoint T (A b σ c)) :
    (X.ToRegular i T ∧ X.fulfills i T (merge X Q R) b) ∨ leftOver X L U w s i T b := by
  rcases mem_union.mp hm with hm|hm
  · rcases fromEarly X h hi K L U hd ht hp hm I hn hy ha with hr|hr
    · exact .inl ⟨hr.1,X.fulfill_lift (B := fun b : Bool => if b then Q else R) true hr.2⟩
    exact .inr hr
  have main := (in_team X).mp hm
  rcases team_external X h hi K ht main I (hI hm) hn ha with hr|⟨rfl,j,hj,ho,hne,hj',hx,f,r,J⟩
  · exact .inl ⟨hr.1,X.fulfill_lift (B := fun b : Bool => if b then Q else R) false hr.2⟩
  refine .inr ⟨j,hj,?_,hne,⟨f,r,J⟩,.inl ⟨rfl,hx,hj'⟩⟩
  intro hf
  have he := (mem_union.mp hf).resolve_right (mt (in_team X).mp ho)
  rcases fromEarly X h hi K L U hd ht hp he J hn hy ha with hr|⟨l,_,hl,hn',⟨g,t,H⟩,_⟩
  · exact X.no_partner_regular h J (X.further_outside (mem_filter.mp hm).1) hne.symm
      (X.incident_meets I) hr.1
  have ee := X.other_unique h J (X.incident_meets H) hn' (X.incident_meets I) hne.symm
  exact hl (ee.symm ▸ mem_union_right _ hm)

end Draft14
end
end Tuza.ColorPlan.RegularIndex
