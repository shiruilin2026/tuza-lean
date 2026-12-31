import Tuza.RegularCorrection

/-! # The two-demand bill and incoming transfers at one enabled site

Payments at separate demands are disjoint, so averaging the two
demands at each site gives exactly the mean size of the correction set.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2
open Tuza.Credits (Outcome Row)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    (X : C.RegularIndex) (K : C.BlockKit) (Q : X.Orders) (s : X.sites)
    (w : X.sites → Bool)

def bill : ℚ := ∑ e ∈ X.demands s, X.cost K s e w (Q w s e)

def fees : ℚ := if w s then ∑ e ∈ X.demands s, (Q w s e).fee else 0

def totalMean (coin : Bool) : ℚ :=
  𝔼 π, 𝔼 c, 𝔼 σ, ((X.corrections K Q w coin π c σ).card : ℚ)

theorem corrections_card (h : IsFeasible (triangles G) F) (coin : Bool)
    (π : Equiv.Perm (Sym2 V)) (c : V → Bool) (σ : C.B → Fin 3) :
    (X.corrections K Q w coin π c σ).card =
      ∑ s, ∑ e ∈ X.demands s, (X.payment K s e w (Q w s e) coin π c σ).card := by
  let B (s : X.sites) (e : Sym2 V) := X.payment K s e w (Q w s e) coin π c σ
  have mem {s e x} (hx : x ∈ B s e) : x = e := by
    unfold B payment at hx
    split at hx
    · exact mem_singleton.mp hx
    simp at hx
  have sub {s x} (hx : x ∈ (X.demands s).biUnion (B s)) : x ∈ X.single s := by
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    exact (mem hx).symm ▸ (mem_erase.mp he).2
  have hd : (↑(univ : Finset X.sites) : Set X.sites).PairwiseDisjoint
      (fun s => (X.demands s).biUnion (B s)) := by
    intro s _ t _ hne
    refine disjoint_left.mpr fun x hx hy => hne (X.single_inj ?_)
    exact singleton_injective (h.owner (X.site s).single (X.site t).single
      (by simpa using sub hx : x ∈ support {X.single s}) (by simpa using sub hy))
  rw [corrections,card_biUnion hd]
  refine sum_congr rfl (fun s _ => card_biUnion ?_)
  intro e _ f _ hne
  exact disjoint_left.mpr fun x hx hy => hne ((mem hx).symm.trans (mem hy))

theorem totalMean_eq (h : IsFeasible (triangles G) F) (coin : Bool) :
    X.totalMean K Q w coin =
      ∑ s, ∑ e ∈ X.demands s, X.mean K s e w (Q w s e) coin := by
  simp only [totalMean,X.corrections_card K Q w h coin,Nat.cast_sum,expect_sum_comm,mean]

theorem bill_total (h : IsFeasible (triangles G) F) :
    ∑ s, X.bill K Q s w = 72 * X.totalMean K Q w true + 44 * X.totalMean K Q w false := by
  simp only [bill,cost,X.totalMean_eq K Q w h,sum_add_distrib,← mul_sum]

theorem disabled (h : IsFeasible (triangles G) F) (hw : w s = false) :
    X.bill K Q s w = 116 ∧ X.fees Q s w = 0 := by
  have hs (e) (he : e ∈ X.demands s) : X.cost K s e w (Q w s e) = 58 :=
    X.cost_forced K s e w _ (X.member h he).1 fun H => Bool.false_ne_true (hw.symm.trans H.1)
  rw [bill,sum_congr rfl hs,sum_const,X.two h s]
  norm_num [fees,hw]

variable {s w} {e f : Sym2 V} {P : X.Plans} {a b : Row} {k γ : ℚ}

def observed (s : X.sites) (e f : Sym2 V) (w : X.sites → Bool) : Outcome :=
  ⟨X.degree s e w,(Q w s e).both.card,(Q w s e).heads.card,
    X.degree s f w,(Q w s f).both.card,(Q w s f).heads.card⟩

theorem demands_eq (h : IsFeasible (triangles G) F) (A : X.Rates P s e f a b k γ) :
    X.demands s = {e,f} := by
  have hs : X.demands s ⊆ {e,f} := by
    intro x hx
    obtain ⟨hn,hm⟩ := mem_erase.mp hx
    rw [A.shape,mem_insert] at hm
    exact hm.resolve_left hn
  exact eq_of_subset_of_card_le hs (by rw [X.two h s,card_pair A.distinct])

theorem enabled (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (A : X.Rates P s e f a b k γ) (hw : w s = true) :
    (X.bill K Q s w : ℝ) + (X.observed Q s e f w).gain a b ≤ 116 ∧
      (X.fees Q s w : ℝ) = (X.observed Q s e f w).requests := by
  have hd := X.demands_eq h.feasible A
  have he := X.member h.feasible (s := s) (e := e) (by rw [hd]; simp)
  have hf := X.member h.feasible (s := s) (e := f) (by rw [hd]; simp)
  have h₁ := (Rat.cast_le (K := ℝ)).mpr (X.cost_enabled K s e w (Q w s e) h hi he.1 he.2 A.first hw)
  have h₂ := (Rat.cast_le (K := ℝ)).mpr (X.cost_enabled K s f w (Q w s f) h hi hf.1 hf.2 A.second hw)
  rw [bill,fees,ite_eq_left hw,hd,sum_pair A.distinct,sum_pair A.distinct]
  simp only [observed,Outcome.gain,Outcome.requests,Requests.fee] at *
  push_cast at *
  exact ⟨by linarith only [h₁,h₂],by ring⟩

end
end Tuza.ColorPlan.RegularIndex
