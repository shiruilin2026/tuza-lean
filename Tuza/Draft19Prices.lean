import Tuza.Late21Solo
import Tuza.LocalScaled

/-! ## The paired-red rule with explicit D′ contributions (§§19, 21)

An ungrouped Z, or G with C₀, has two requests. For G without C₀ the first
contact is always purchased. The two flags x and y record membership in
the actual set of D′ requests. The coordinates i and j address the common
draw of permissions. No vertex bit enters the price or choice of policy. -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}

def allowed (solo : Bool) : ℚ := if solo then 85/2 else 28

def firstCharge (solo x y : Bool) : ℚ :=
  if solo then 0 else if x then (if y then 10 else 43/4) else 0

def secondCharge (solo x y : Bool) : ℚ :=
  if y then (if solo then 4 else if x then 10 else 43/4) else 0

/-- No request is sent to the opposite end when the red is bought locally. -/
def firstRule (solo x y : Bool) (N : Tuza.Requests.Neighbor) : Option Rule :=
  if solo || x then none else if y then some (Tuza.Requests.remaining N) else some (routine N)

def secondRule (solo x y : Bool) (M : Tuza.Requests.Neighbor) : Option Rule :=
  if y then none else if solo then some (routine M)
    else if x then some (Tuza.Requests.remaining M) else some (routine M)

def send : Option Rule → ℚ
  | none => 0
  | some p => p.transfer

def own (b : Bool) (v : Fin 72) : Option Rule → Prop
  | none => True
  | some p => p.policy.granted b v

theorem charges (solo x y : Bool) :
    0 ≤ firstCharge solo x y ∧ firstCharge solo x y ≤ 43/4 ∧
    0 ≤ secondCharge solo x y ∧ secondCharge solo x y ≤ 43/4 ∧
    (x = false → firstCharge solo x y = 0) ∧
    (y = false → secondCharge solo x y = 0) := by
  cases solo <;> cases x <;> cases y <;> norm_num [firstCharge,secondCharge]

theorem short_payments (h₁ : {e,f,r} ∈ triangles G) (h₂ : {g,k,r} ∈ triangles G)
    (hne : ({e,f,r} : Edges V) ≠ {g,k,r})
    (solo x y : Bool) (N M : Tuza.Requests.Neighbor) (i j : I) :
    ∃ B : Tuza.Requests.Purchase I V,
      (∀ s, Cut.Reads 8 (B true s)) ∧
      Tuza.Requests.bill B + (send (firstRule solo x y N) + send (secondRule solo x y M)) ≤
        allowed solo + (firstCharge solo x y + secondCharge solo x y) ∧
      ∀ b s c, (own b (s i) (firstRule solo x y N) ∧ act e f c ∨
        own b (s j) (secondRule solo x y M) ∧ act g k c) → r ∈ B b s c := by
  cases solo
  · cases x <;> cases y
    · let P := ZPolicy.none N M i j
      refine ⟨_,fun s => P.local_short s e f g k r,?_,?_⟩
      · simpa [allowed,firstCharge,secondCharge,firstRule,secondRule,send,ZPolicy.transfer,P]
          using P.short_price h₁ h₂ hne
      exact fun _ _ _ h => P.short_hit h
    · let P := ZPolicy.one N i
      refine ⟨_,fun s => P.local_short s g k e f r,?_,?_⟩
      · have H := P.short_price h₂ h₁ hne.symm
        simp only [P,ZPolicy.transfer] at H
        simp [allowed,firstCharge,secondCharge,firstRule,secondRule,send,P]
        linarith only [H]
      exact fun _ _ _ h => P.short_hit h.symm
    · let P := ZPolicy.one M j
      refine ⟨_,fun s => P.local_short s e f g k r,?_,?_⟩
      · have H := P.short_price h₁ h₂ hne
        simp only [P,ZPolicy.transfer] at H
        simp [allowed,firstCharge,secondCharge,firstRule,secondRule,send,P]
        linarith only [H]
      exact fun _ _ _ h => P.short_hit h
    · let P : ZPolicy I := .both
      refine ⟨_,fun s => P.local_short s e f g k r,?_,?_⟩
      · have H := P.short_price h₁ h₂ hne
        simp only [P,ZPolicy.transfer] at H
        simp [allowed,firstCharge,secondCharge,firstRule,secondRule,send,P]
        linarith only [H]
      exact fun _ _ _ h => P.short_hit h
  cases y
  · refine ⟨fun b s c => paired I e f r b s c ∪ Tuza.Requests.direct (routine M) j g k r b s c,
      fun s => (buy_local (act_local e f) r).binary (direct_local (routine M) j s g k r),?_,?_⟩
    · simpa [allowed,firstCharge,secondCharge,firstRule,secondRule,send]
        using G_unpaired h₁ h₂ M j
    rintro b s c (⟨_,h⟩|h)
    · exact mem_union_left _ (mem_buy h)
    exact mem_union_right _ (mem_buy h)
  refine ⟨twoRed I e f g k r,twoRed_local _ _ _ _ _ _,?_,?_⟩
  · simp [allowed,firstCharge,secondCharge,firstRule,secondRule,send]
    linarith only [G_paired I h₁ h₂ hne]
  exact fun _ _ _ h => mem_buy (h.imp And.right And.right)

end
end Tuza.ColorPlan.Draft19
