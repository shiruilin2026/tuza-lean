import Tuza.ScarceOrdinary
import Tuza.ScarceXTail

/-! # Local heads tests for §20

The priority comparison orders actual demands. An activation test may
equivalently use the noncrossing exterior red or the crossing partner.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Credits (bit halfPow boundedNet)
open Credits.Priority (earlier)
open Tickets (mass)

abbrev Order (V : Type*) := Equiv.Perm (Sym2 V)
abbrev Duty (V : Type*) := Order V → Finset (Sym2 V) → Sym2 V → Prop
abbrev Purchase (V : Type*) := Order V → (V → Bool) → Finset (Sym2 V)

def LocalPurchase (P : Purchase V) (e : Sym2 V) :=
  (∀ π c, P π c ⊆ {e}) ∧ ∀ π, ∃ W : Finset V, W.card ≤ 7 ∧
    ∀ c d : V → Bool, (∀ v ∈ W, c v = d v) → P π c = P π d

def BlockKit.Bid (K : C.BlockKit) (S : Finset (Sym2 V)) (f : Sym2 V) (D : Duty V)
    (p : ℚ) :=
  ∃ P : Purchase V, LocalPurchase P f ∧
    (∀ π c σ T k, C.Incidence S T f k → D π T k → ¬ K.secured true σ c T → f ∈ P π c) ∧
    72 * (𝔼 π, 𝔼 c, ((P π c).card : ℚ)) ≤ p

def redDuty (A : Finset (Sym2 V)) : Duty V := fun _ _ k => k ∈ A
def splitDuty (e : Sym2 V) (A : Finset (Sym2 V)) : Duty V :=
  fun π T _ => ∃ a ∈ earlier π e A, a ∈ T
def allDuty : Duty V := fun _ _ _ => True
def noDuty : Duty V := fun _ _ _ => False

variable {A B : Finset (Sym2 V)} {D J : Duty V} {K : C.BlockKit}

theorem BlockKit.Bid.restrict {p q : ℚ} (P : K.Bid S f D p) (hp : p ≤ q)
    (hh : ∀ π c σ T k, C.Incidence S T f k → J π T k → ¬ K.secured true σ c T → D π T k) :
    K.Bid S f J q := by
  obtain ⟨P,hl,hh',hc⟩ := P
  exact ⟨P,hl,fun π c σ T k I hJ hn => hh' π c σ T k I (hh π c σ T k I hJ hn) hn,hc.trans hp⟩

theorem BlockKit.no_bid (K : C.BlockKit) (S : Finset (Sym2 V)) (f : Sym2 V) :
    K.Bid S f noDuty 0 :=
  ⟨fun _ _ => ∅,⟨fun _ _ => empty_subset _,fun _ => ⟨∅,by simp,fun _ _ _ => rfl⟩⟩,
    fun _ _ _ _ _ _ hd => False.elim hd,by simp⟩

theorem BlockKit.cross_bid (K : C.BlockKit) (S : Finset (Sym2 V)) (he : e ∈ G.edgeSet) :
    K.Bid S e allDuty 36 := by
  refine ⟨fun _ => crossingPay e,⟨fun _ c => ?_,fun _ => ?_⟩,?_,?_⟩
  · dsimp only [crossingPay]
    split <;> simp
  · obtain ⟨W,hw,hh⟩ := tests_local_bits (C := C) (e := e) (A := ∅) (by simp [Tests])
    exact ⟨W,hw.trans (by simp),fun c d hd => by simp [crossingPay,(hh c d hd).1]⟩
  · exact fun _ _ _ _ _ I _ hn => by simp [crossingPay,(I.unpaid hn).1]
  simp only [crossing_mean he,Fintype.expect_const]
  norm_num

theorem OuterList.bid (H : C.OuterList e A) (hf : IsFeasible (triangles G) F)
    (K : C.BlockKit) (S : Finset (Sym2 V)) (he : e ∈ G.edgeSet)
    {n : ℕ} (hn : A.card ≤ n) (hn' : n ≤ 5) :
    K.Bid S e (redDuty A) (36 * (1 - halfPow n)) := by
  let P (c : V → Bool) := if redActive e A c then ({e} : Finset _) else ∅
  refine ⟨fun _ => P,⟨fun _ c => ?_,fun _ => ?_⟩,?_,?_⟩
  · dsimp only [P]
    split <;> simp
  · obtain ⟨W,hw,hh⟩ := H.local_bits hf
    exact ⟨W,by omega,fun c d hd => by simp [P,(hh c d hd).2]⟩
  · intro π c σ T k I hD hm
    obtain ⟨_,hc,hr⟩ := I.at_outer hf hm
    simp [P,show redActive e A c from ⟨hc,k,hD,hr⟩]
  have hm : (𝔼 c, ((P c).card : ℚ)) = mass (redActive e A) := by
    apply expect_congr rfl
    intro c _
    by_cases h : redActive e A c <;> simp [P,h]
  rw [Fintype.expect_const,hm]
  linarith only [H.chance hf he,Credits.halfPow_anti hn]

theorem OuterList.incoming (H : C.OuterList e A) (J : C.OuterList e B)
    (hf : IsFeasible (triangles G) F) (K : C.BlockKit) (S : Finset (Sym2 V)) (he : e ∈ G.edgeSet)
    (hn : A.card ≤ 2) (u : ℚ) :
    K.Bid S e (redDuty (A ∪ B)) (boundedNet (halfPow A.card) u B.card + u * B.card) := by
  by_cases hb : 3 ≤ B.card
  · exact (K.cross_bid S he).restrict (by simp [boundedNet,hb]) (fun _ _ _ _ _ _ _ _ => trivial)
  apply ((H.union J).bid hf K S he (card_union_le A B) (by omega)).restrict
  · simp [boundedNet,hb,Credits.requestNet,Credits.halfPow_add]
  exact fun _ _ _ _ _ _ h _ => h

theorem OuterList.request (H : C.OuterList e A) (hf : IsFeasible (triangles G) F)
    (K : C.BlockKit) (S : Finset (Sym2 V)) (he : e ∈ G.edgeSet) (u : ℚ) :
    K.Bid S e (redDuty A) (boundedNet 1 u A.card + u * A.card) := by
  simpa [halfPow] using (show C.OuterList e ∅ from by simp [OuterList]).incoming H hf K S he
    (by simp) u

theorem Tests.priority_bid (H : C.Tests e A) (hf : IsFeasible (triangles G) F)
    (K : C.BlockKit) (S : Finset (Sym2 V)) (he : e ∈ G.edgeSet) (hne : e ∉ A)
    (hn : A.card ≤ 5) :
    K.Bid S e (splitDuty e A) (36 * (1 - 2 * Credits.phi A.card)) := by
  let B (π : Order V) := earlier π e A
  have hb (π) : (B π).card ≤ 5 := (card_filter_le _ _).trans hn
  have ht (π) : C.Tests e (B π) := fun a ha => H a (mem_filter.mp ha).1
  refine ⟨fun π => onDemand e (B π),⟨fun _ _ => ?_,?_⟩,?_,?_⟩
  · dsimp only [onDemand]
    split <;> simp
  · intro π
    obtain ⟨W,hw,hh⟩ := tests_local_bits (ht π)
    refine ⟨W,hw.trans (by have := hb π; omega),?_⟩
    intro c d hd
    simp [onDemand,(hh c d hd).1,(hh c d hd).2]
  · intro π c σ T k I hd hm
    obtain ⟨a,ha,hT⟩ := hd
    have hp : ¬Pass e (B π) c := fun h => hm ⟨a,hT,.inl ⟨(ht π _ ha).blue,h.2 _ ha⟩⟩
    simp [onDemand,hp,(I.unpaid hm).1]
  have hm := expect_le_expect (s := univ) (fun π _ => onDemand_mean (ht π) hf he)
  simp only [rate,not_lt.mpr (hb _),↓reduceIte,← expect_div,expect_sub_distrib,
    Fintype.expect_const] at hm
  have hr : (𝔼 π, halfPow (B π).card) = 2 * Credits.phi A.card := Credits.Priority.rank_mean A hne
  linarith only [hm,hr]


end
end Tuza.ColorPlan

