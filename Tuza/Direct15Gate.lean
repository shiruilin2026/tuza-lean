import Tuza.Direct15Policy

/-! # Section 15. The two actual permissions at U₂
Use an independent coordinate of the same contact draw for each request
and the same priority order for all unrequested, unpaid contacts. -/
namespace Tuza.ColorPlan.RegularIndex.Direct15
open Finset Sym2 FullCut Tuza.Requests Tuza.Tickets
open Tuza.Credits (bit)
open Tuza.Credits.Priority
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {i : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (prepaid : Finset (Edges V))
    (X : C.RegularIndex) (P : X.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z)
    (A : C.Giant S f e m a r i) (U : C.SideBase S f p q d l) (hl : l ∉ extended G F)

open Draft14 (Coin)

abbrev Draw2 (V : Type*) := Order V × Coin V
abbrev Allow (V : Type*) := Edges V → Fin 72 → Prop

def Fair (inbox : Finset (Edges V)) (allow : Allow V) : Prop :=
  ∀ T ∈ inbox, 1/2 ≤ 𝔼 t, bit (allow T t)

/-- An individual request uses the actual contact as coordinate. Full
permission is the constant test. All other tests compare actual demands. -/
inductive Gate (T : Edges V) (f p : Sym2 V) : (Draw2 V → Prop) → Bool → Prop
  | localTest {paid : Bool} (Q : Fin 72 → Prop) (hq : grantFloor paid ≤ 𝔼 t, bit (Q t)) :
      Gate T f p (fun z => Q (z.2 T)) paid
  | orderTest (hp : f ≠ p) : Gate T f p (fun z => key z.1 f < key z.1 p) false

namespace Gate
variable {E H : Draw2 V → Prop} {b₁ b₂ : Bool}

theorem floor (A : Gate T f p E b₁) :
    grantFloor b₁ ≤ (𝔼 z, bit (E z)) := by
  cases A with
  | localTest Q hq =>
    rw [prod_mean]
    simpa only [Fintype.expect_const,draw_mean T (fun t => bit (Q t))]
  | orderTest hne =>
    rw [prod_mean]
    simp only [Fintype.expect_const]
    exact le_of_eq (priority_half hne).symm

def half (E : Draw2 V → Prop) (z : Draw2 V) : ℚ := (1 + bit (E z))/2

theorem local_factor (Q : Fin 72 → Prop) (B : Gate R f q H b₂) (htr : T ≠ R) :
    (𝔼 z, half (fun z => Q (z.2 T)) z * half H z) =
      (𝔼 z, half (fun z => Q (z.2 T)) z) * (𝔼 z, half H z) := by
  let W := fun t => (1 + bit (Q t))/2
  have hx (π : Order V) :
      (𝔼 s, W (s T) * half H (π,s)) = (𝔼 t, W t) * (𝔼 s, half H (π,s)) := by
    apply fresh_test T W (fun s => half H (π,s))
    intro s u hh
    cases B with
    | localTest Y _ => simp only [half,hh R htr.symm]
    | orderTest _ => rfl
  rw [prod_mean,prod_mean (half _),prod_mean (half H)]
  change (𝔼 π, 𝔼 s, W (s T) * half H (π,s)) =
    (𝔼 _π : Order V, 𝔼 s : Coin V, W (s T)) * _
  simp only [hx,Fintype.expect_const,draw_mean T W,← mul_expect]

theorem price_of_factor (hf : IsFeasible (triangles G) F) (he : f ∈ G.edgeSet)
    (D : C.Trial f p) (D' : C.Trial f q)
    (A : Gate T f p E b₁) (B : Gate R f q H b₂)
    (hm : (𝔼 z, half E z * half H z) = (𝔼 z, half E z) * (𝔼 z, half H z)) :
    72 * (𝔼 z, 𝔼 c, ((grantTake f p q (E z) (H z) c).card : ℚ)) +
      grantFee b₁ + grantFee b₂ ≤ 63/4 := by
  have h₀ := expect_le_expect (s := univ) fun z _ => grantTake_point hf he D D' (E z) (H z)
  change _ ≤ (𝔼 z, (1/2 - half E z * half H z / 2)) at h₀
  rw [expect_sub_distrib,Fintype.expect_const,←expect_div,hm] at h₀
  simp only [half,←expect_div,expect_add_distrib,Fintype.expect_const] at h₀
  have h₁ : (1 + grantFloor b₁)/2 ≤ (1 + 𝔼 z, bit (E z))/2 := by linarith only [A.floor]
  have h₂ : (1 + grantFloor b₂)/2 ≤ (1 + 𝔼 z, bit (H z))/2 := by linarith only [B.floor]
  have hu := mul_le_mul h₁ h₂ (by cases b₂ <;> norm_num [grantFloor])
    (le_trans (by cases b₁ <;> norm_num [grantFloor]) h₁)
  cases b₁ <;> cases b₂ <;> norm_num [grantFloor,grantFee] at hu ⊢ <;> linarith only [hu,h₀]

theorem price (hf : IsFeasible (triangles G) F) (he : f ∈ G.edgeSet)
    (D : C.Trial f p) (D' : C.Trial f q)
    (A : Gate T f p E b₁) (B : Gate R f q H b₂) (htr : T ≠ R) (hne : p ≠ q) :
    72 * (𝔼 z, 𝔼 c, ((grantTake f p q (E z) (H z) c).card : ℚ)) +
      grantFee b₁ + grantFee b₂ ≤ 63/4 := by
  cases A with
  | localTest Q hQ =>
    exact price_of_factor hf he D D' (.localTest Q hQ) B (local_factor Q B htr)
  | orderTest he' =>
    cases B with
    | localTest Q hQ =>
      apply price_of_factor hf he D D' (.orderTest (T := T) he') (.localTest (T := R) Q hQ)
      rw [mul_comm (𝔼 z, _),←local_factor Q (.orderTest he') htr.symm]
      exact expect_congr rfl fun _ _ => mul_comm _ _
    | orderTest he'' =>
      rw [prod_mean]
      simp only [Fintype.expect_const]
      norm_num [grantFee]
      linarith only [grantTake_priority hf he D D' he' he'' hne]

end Gate
end
end Tuza.ColorPlan.RegularIndex.Direct15
