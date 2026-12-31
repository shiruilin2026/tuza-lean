import Tuza.UnsharedExact

/-! # One shared-red duty may be paid by the short purchase on a prescribed split event -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R U W Z : Edges V} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets


include h in
theorem Giant.shared_rate (A : C.Giant S f e m a r i)
    (U : C.SideBase S f e q d l) (hl : l ∉ extended G F) (hn : l ≠ r)
    (ht : {f,b,r} ∈ triangles G) : mass (baseNeed f b e a q) = 3/16 := by
  have h₁ := (two_and_extra h A.single A.second A.first (A.distinct h.feasible).1.symm
    A.triangle ht U.triangle A.tag (.inl ⟨hl,rfl⟩) hn.symm).2
  have h₂ := Tuza.Requests.together A.triangle ht (by
    intro he
    have hm : f ∈ ({e,a,r} : Finset _) := by rw [he]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    exact A.outer (mem_union_left _ (((hm.resolve_left (A.distinct h.feasible).1).resolve_left
      ((A.side h.feasible).miss h.feasible A.single A.first)) ▸ IsFeasible.single_sub A.single A.first)))
  have h₃ := Tickets.partition (fun c => act e a c ∧ act f b c) (act e q)
  have h₄ := Tickets.partition (act f b) (fun c => act e a c ∧ ¬act e q c)
  rw [show (fun c => (act e a c ∧ act f b c) ∧ act e q c) =
    (fun c => act e a c ∧ act e q c ∧ act f b c) by ext; tauto,h₁,h₂] at h₃
  rw [show (fun c => act f b c ∧ act e a c ∧ ¬act e q c) =
    (fun c => (act e a c ∧ act f b c) ∧ ¬act e q c) by ext; tauto,
    Tuza.Requests.activation ht] at h₄
  unfold baseNeed
  linarith only [h₃,h₄]

end
end Tuza.ColorPlan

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

open Credits (halfPow bit)
variable {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}
    {R : Finset (Edges V)} (Q : X.Orders)

def savedHead (i : Fin (singleCount F)) (f g a b q : Sym2 V)
    (R : Finset (Edges V)) (w : JointDraw V) (s : Draw (ContactIndex V)) (c : V → Bool) :=
  if X.pattern i (X.splitsLong D i f) R s then baseWithSlot f q g a b q True c
  else X.keptLong D L Q i f w true s c

def savedPrice (n e : ℕ) : ℚ :=
  36 - 36 * halfPow e * (3/4)^n - 9/2 * halfPow n

include h
theorem saved_rate (hf : f ∈ X.entry i)
    (hw : ∀ w, X.fixedLong D L Q i f w true ⊆ C.exteriorBases f)
    (hR : R ⊆ X.splitsLong D i f) (hs : (C.exteriorBases f).card + R.card = 1)
    (ht : mass (baseNeed f q g a b) = 3/16) (w : JointDraw V) :
    72 * (𝔼 s, 𝔼 c, ((X.savedHead D L Q i f g a b q R w s c).card : ℚ)) ≤
      savedPrice (X.splitsLong D i f).card (C.exteriorBases f).card := by
  let S := X.splitsLong D i f
  let E := (C.exteriorBases f).card
  have hh (s : Draw (ContactIndex V)) :
      (𝔼 c, ((X.savedHead D L Q i f g a b q R w s c).card : ℚ)) ≤
      1/2 - halfPow E * halfPow (X.declined i true S s).card / 2 -
        (1/16) * bit (X.pattern i S R s) := by
    by_cases hp : X.pattern i S R s
    · rw [X.pattern_declined hR hp,←Credits.halfPow_add,show E + R.card = 1 from hs,
        Credits.bit_yes hp]
      have hq : (𝔼 c, ((X.savedHead D L Q i f g a b q R w s c).card : ℚ)) =
          mass (baseNeed f q g a b) := by
        refine expect_congr rfl fun c _ => ?_
        change X.pattern i (X.splitsLong D i f) R s at hp
        by_cases hh : baseNeed f q g a b c <;> simp [savedHead,hp,baseWithSlot,hh,bit]
      rw [hq,ht]
      norm_num [halfPow]
    rw [Credits.bit_no hp,mul_zero,sub_zero,← Credits.halfPow_add]
    change ¬X.pattern i (X.splitsLong D i f) R s at hp
    have he := h.feasible.occupied_edges (IsFeasible.single_sub (X.entry_single i) hf)
    have hm := longTake_bound h.feasible he (X.refusal_tests D L Q i f w true s)
    rw [Credits.halfPow_succ] at hm
    have hc := (X.refusals_count h D L Q i f w true s).trans
      (Nat.add_le_add_right (card_le_card (hw w)) _)
    refine le_trans ?_ (hm.trans (sub_le_sub_left
      (div_le_div_of_nonneg_right (Credits.halfPow_anti hc) (by norm_num)) _))
    refine expect_le_expect fun c _ => ?_
    by_cases hn : longTake f (X.refusals D L Q i f w true s) c <;>
      simp [savedHead,hp,keptLong,hn]
  have hb := expect_le_expect (s := univ) (fun s _ => hh s)
  rw [expect_sub_distrib,expect_sub_distrib,Fintype.expect_const,←expect_div,←mul_expect,
    ←mul_expect,X.pattern_mean,X.decline_factor] at hb
  unfold savedPrice
  unfold S E at hb
  linarith only [hb]

end
end Tuza.ColorPlan.RegularIndex
