import Tuza.DuoCheapCount

/-! # The cost when one opposing basic triangle is covered on heads -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n b' l' s' : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {α x y z w u v : V}


open Tuza.Requests
open Credits (bit)

def DuoCoverage (K : C.BlockKit) (S W : Edges V) : Prop :=
  ∃ (R : C.TicketSite S) (A : C.MarkBuy), markBill (C := C) A + R.netFee ≤ 75 ∧ R.DuoRoles ∧
    ∀ b σ c T e k, C.Incidence S T e k → ¬ C.Dispensable S T → ¬K.secured b σ c T →
      Disjoint T (A b σ c) → (b = true ∧ T = W) ∨ R.Due T b c

include h in
theorem ShortDuo.coverage (K : C.BlockKit)
    (A : C.ShortDuo S e f g r s) (hg : C.fullTriangles g = ∅)
    (hc : (C.exteriorBases e).card + (C.exteriorBases f).card ≤ 2)
    (he : ¬C.HasBasicSpoke e) (hf : ¬C.HasBasicSpoke f)
    (B : C.Primary e p r) : C.DuoCoverage K S {e,p,r} := by
  obtain ⟨q,J⟩ := A.second.basic.primary
  let U := C.exteriorBases e ∪ C.exteriorBases f
  have hU : ∀ T ∈ U, C.LightEligible S T := by
    intro T ht
    rcases mem_union.mp ht with h₁|h₂
    · exact ⟨e,A.left,h₁,he⟩
    exact ⟨f,A.right,h₂,hf⟩
  obtain ⟨R,hR,hr,_,hd⟩ := TicketSite.light_receipt h.feasible A.single hU
  obtain ⟨Y,hy,hY⟩ := (A.empty_tail h K hg).home_at
  let Z (c : V → Bool) : Edges V := if act f q c then {f} else ∅
  refine ⟨R,fun b σ c => if b then Z c else Y c σ,?_,hr,?_⟩
  · have hv : (U.card : ℚ) ≤ 2 := by exact_mod_cast (card_union_le _ _).trans hc
    have hp := hr.net_cap
    rw [hR] at hp
    have heq (c) : ((Z c).card : ℚ) = bit (act f q c) := by
      by_cases h : act f q c <;> simp [Z,h]
    have hZ : (𝔼 c, ((Z c).card : ℚ)) = 1/4 := by
      simp only [heq]
      exact Tuza.Requests.activation J.triangle
    simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const,hZ]
    linarith only [hv,hp,hY]
  intro b σ c T d k I hD hu ha
  cases b
  · exact (hy c σ T d k I hD hu ha).elim
  have ht := I.2.2.1
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · rcases A.duo_old h.feasible I hu B with rfl|hh
    · exact .inl ⟨rfl,rfl⟩
    exact .inr (hd K σ c T (mem_union_left _ hh) hu)
  · rcases A.swap.duo_old h.feasible I hu J with rfl|hh
    · have hact := BlockKit.unpaid_act hu
        (C.single_edge_blue h.feasible A.single A.right) J.trial.blue
      exact False.elim (disjoint_left.mp ha I.demand_mem (by simp [Z,hact]))
    exact .inr (hd K σ c T (mem_union_right _ hh) hu)
  exact False.elim (notMem_empty _ (hg ▸ I.full))

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

theorem duo_covered_paid (H : C.DuoCoverage K (X.entry i) T) (ho : X.offSite T) :
    X.HeadPaid K P D L true i 75 := by
  obtain ⟨R,A,hp,hr,hA⟩ := H
  refine ⟨R,fun _ => X.noRequests,fun _ _ => A,?_,?_,hr.safe⟩
  · have hh := (Rat.cast_le (K := ℝ)).mpr hp
    simpa only [ClaimCost,Fintype.expect_const,X.no_orders P,zero_add,Rat.cast_add,Rat.cast_ofNat] using hh
  intro w b σ c s U e k I hd hn hh
  rcases hA b σ c U e k I hd hn hh with ⟨rfl,rfl⟩|hu
  · exact .inl ⟨rfl,rfl,ho⟩
  exact .inr (.inr (.inl hu))

end RegularIndex
end
end Tuza.ColorPlan
