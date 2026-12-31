import Tuza.ScarceRestricted

/-! # A uniform price and duty table for §20

In the ordinary cases the whole basic list is protected. Outside
requests are indexed by their exterior class on the long demand.
At B, P or L the first incoming payment covers the entire demand.
For a sole restricted transfer at large C, use Scarce.C_restricted.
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


inductive ScarceRate
  | direct
  | split
  | B
  | C3
  | C4
  | L
  | P
  deriving DecidableEq

namespace ScarceRate
def incoming (n : ℕ) : ScarceRate → ℚ
  | .direct => 0
  | .split | .C3 => 39/4 * n
  | .C4 => (if 2 ≤ n then 43/4 else 12) * n
  | .B | .P => if n = 0 then 0 else 15/2
  | .L => if n = 0 then 0 else 3/4

def sends (n : ℕ) : ScarceRate → Bool
  | .direct | .split | .C4 => false
  | .C3 => true
  | _ => decide (n = 0)

def demand (C : ColorPlan G F) (S Q : Finset (Sym2 V)) (f : Sym2 V)
    (Bids : Finset (Sym2 V)) : ScarceRate → Duty V
  | .direct => allDuty
  | .split => C.homeDuty S Q
  | .B => if Q.card = 0 then splitDuty f Bids else allDuty
  | .L => if Q.card = 0 then splitDuty f (C.matchL S f) else allDuty
  | .P => if Q.card = 0 then noDuty else allDuty
  | .C3 | .C4 => redDuty Q

theorem incoming_le (n : ℕ) (a : ScarceRate) : incoming n a ≤ 12 * n := by
  have hn : (0 : ℚ) ≤ n := by positivity
  by_cases h : n = 0
  · cases a <;> norm_num [incoming,h]
  have hp : (1 : ℚ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
  cases a <;> simp only [incoming,h,↓reduceIte] <;> (try split) <;> linarith

theorem receives (C : ColorPlan G F) (S Q : Finset (Sym2 V)) (f : Sym2 V)
    (Bids : Finset (Sym2 V)) (a : ScarceRate) (π : Order V) (T : Finset (Sym2 V))
    (hk : k ∈ Q) : demand C S Q f Bids a π T k := by
  have h : Q.card ≠ 0 := (card_pos.mpr ⟨_,hk⟩).ne'
  cases a <;> simp [demand,h,homeDuty,allDuty,redDuty,hk]

end ScarceRate

/-- A row with actual geometric hypotheses. -/
inductive PriceRow (C : ColorPlan G F) (S : Finset (Sym2 V))
    (f g m : Sym2 V) : ScarceRate → Prop
  | direct (H : ∀ K : C.BlockKit, K.WeakPlan S f allDuty 86) : PriceRow C S f g m .direct
  | split (k l : Sym2 V) (H : C.SplitBases S f g m k l) : PriceRow C S f g m .split
  | B (hg : (C.exteriorOptions g).card = 2) (hm : C.fullTriangles m = ∅) :
      PriceRow C S f g m .B
  | C3 (hg : (C.exteriorOptions g).card = 3) (hm : C.fullTriangles m = ∅) :
      PriceRow C S f g m .C3
  | C4 (hg : 4 ≤ (C.exteriorOptions g).card) (hm : C.fullTriangles m = ∅) :
      PriceRow C S f g m .C4
  | L (r : Sym2 V) (hg : (C.exteriorOptions g).card = 1)
      (hm : C.fullTriangles m = ∅) (H : C.PriorityL S f g r) : PriceRow C S f g m .L
  | P (r : Sym2 V) (hg : C.exteriorOptions g = {r}) (hm : C.exteriorOptions m = {r})
      (H : C.PriorityP S f) (hg' : C.fullTriangles g = C.exteriorBases g)
      (hm' : C.fullTriangles m = C.exteriorBases m) : PriceRow C S f g m .P

include h hi

theorem ScarceCase.rate (A : C.Scarce S f g m) (E : C.ScarceCase S f g m) :
    ∃ a, C.PriceRow S f g m a := by
  cases E with
  | zero hf H => exact ⟨_,.direct (fun K => A.zero_plan h hi K hf H)⟩
  | X k l H => exact ⟨_,.split _ _ H⟩
  | bare _ hg hm => exact ⟨_,.direct (fun K => A.bare_plan h hi K hg hm)⟩
  | short _ hg hm hl => exact ⟨_,.direct (fun K => A.short_plan h hi K hg hm hl)⟩
  | few _ hg hm H => exact ⟨_,.direct (fun K => A.few_plan h K hg hm H)⟩
  | BC _ hg hm _ =>
    by_cases h₂ : (C.exteriorOptions g).card = 2
    · exact ⟨_,.B h₂ hm⟩
    by_cases h₃ : (C.exteriorOptions g).card = 3
    · exact ⟨_,.C3 h₃ hm⟩
    exact ⟨_,.C4 (by omega) hm⟩
  | L r _ hg hm H => exact ⟨_,.L r hg hm H⟩
  | P r _ hg hm H hg' hm' => exact ⟨_,.P r hg hm H hg' hm'⟩

theorem OrderedLists.price_row {x y z : V} (A : C.OrderedLists x y z)
    (h₀ : C.basicSize s(x,y) = 0) :
    ∃ f g m a, C.Scarce (tri x y z) f g m ∧ C.PriceRow (tri x y z) f g m a := by
  obtain ⟨f,g,m,D,E⟩ := A.scarce_cases h hi h₀
  obtain ⟨a,H⟩ := E.rate h hi D
  exact ⟨f,g,m,a,D,H⟩

namespace KLabels
variable {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Finset (Sym2 V)))
    (I : C.RegularIndex) (P : I.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ I.single z)

omit hi in
def remittance (S : Finset (Sym2 V)) (f : Sym2 V) : ℝ :=
  I.priorityFee P h.feasible S f + (L.pay M pre S f : ℝ)

def bids (S : Finset (Sym2 V)) (f g : Sym2 V) :=
  L.splitB M pre I P S f g ∪ C.matchB S f g

include hd

theorem offer {a : ScarceRate} (A : C.Scarce S f g m) (E : C.PriceRow S f g m a)
    (K : C.BlockKit) {Q : Finset (Sym2 V)} (hQ : Q ⊆ C.basicKeys f) :
    ∃ q : ℚ, K.WeakPlan S f (a.demand C S Q f (L.bids M pre I P S f g)) q ∧
      (q : ℝ) + (if a.sends Q.card then L.remittance h M pre I P S f else 0) ≤
        86 + (ScarceRate.incoming Q.card a : ℝ) := by
  cases E with
  | direct H => exact ⟨_,H K,by norm_num [ScarceRate.sends,ScarceRate.incoming]⟩
  | split _ _ X =>
    exact ⟨_,X.plan h hi K hQ,by norm_num [ScarceRate.sends,ScarceRate.incoming]⟩
  | B hg hm =>
    by_cases hz : Q.card = 0
    · obtain ⟨q,hq,hb⟩ := L.assigned_B h hi M pre I P hd A K hg hm
      refine ⟨q,by simpa [ScarceRate.demand,hz,bids] using hq,?_⟩
      simpa [ScarceRate.sends,ScarceRate.incoming,hz,remittance,add_assoc] using hb
    exact ⟨_,by simpa [ScarceRate.demand,hz] using A.B_incoming h K hg hm,
      by norm_num [ScarceRate.sends,ScarceRate.incoming,hz]⟩
  | L r hg hm H =>
    by_cases hz : Q.card = 0
    · refine ⟨_,by simpa [ScarceRate.demand,hz] using A.L_plan h hi K hg hm H,?_⟩
      norm_num [ScarceRate.sends,ScarceRate.incoming,hz,remittance,pay,L.no_L h hi M pre H]
      linarith only [I.fee_bound h hi P h.feasible (S := S) (f := f),I.L_neighbors h P H]
    exact ⟨_,by simpa [ScarceRate.demand,hz] using A.L_incoming h K hg hm,
      by norm_num [ScarceRate.sends,ScarceRate.incoming,hz]⟩
  | P r hg hm H hg' hm' =>
    by_cases hz : Q.card = 0
    · refine ⟨_,by simpa [ScarceRate.demand,hz] using A.P_priority h hi K hg hm hg' hm',?_⟩
      norm_num [ScarceRate.sends,ScarceRate.incoming,hz,remittance,pay,L.no_P h hi M pre H]
      have hc : ((I.enabledBasic P S f).card : ℝ) ≤ 4 :=
        by exact_mod_cast I.P_neighbors h hi P H A.single
      linarith only [I.fee_count h hi P h.feasible (S := S) (f := f),hc]
    exact ⟨_,by simpa [ScarceRate.demand,hz] using A.P_incoming h K hg hm hg' hm',
      by norm_num [ScarceRate.sends,ScarceRate.incoming,hz]⟩
  | C3 hg hm =>
    refine ⟨_,A.C_three h hi K hg hm hQ,?_⟩
    have W := OptionSide.of_count A.second A.single A.fg.symm A.blank
      (by rw [← card_exteriorOptions A.single A.second,hg]; decide)
    have hc : ((I.enabledBasic P S f).card : ℝ) ≤ 3 := by
      exact_mod_cast ((I.C_neighbors h hi P A hg.ge).1.trans hg.le)
    norm_num [ScarceRate.sends,ScarceRate.incoming,remittance,pay,L.no_C h hi M pre W hg.ge]
    linarith only [I.fee_count h hi P h.feasible (S := S) (f := f),hc]
  | C4 hg hm =>
    exact ⟨_,A.C_many h hi K hg hm hQ,by norm_num [ScarceRate.sends,ScarceRate.incoming]⟩

end KLabels


end
end Tuza.ColorPlan

