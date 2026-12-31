import Tuza.SharedTicketsPool

/-! # Tail protection at every basic incidence, including class X

A basic incidence which is dispensable forces the two certifying
bases. In this case the earlier price calculation bought the long
demand outright on tails. We retain this fact in the rule itself. -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {K : C.BlockKit} {D J : Duty V} {v₀ : ℚ}

def Drops (C : ColorPlan G F) (S : Finset (Sym2 V)) (f : Sym2 V) : Prop :=
  ∃ T k, C.Incidence S T f k ∧ C.BasicKey f k ∧ C.Dispensable S T

def BlockKit.WeakRule.basicTail (R : K.WeakRule S f D v₀) :=
  ∀ c σ T e k, C.Incidence S T e k → C.BasicKey e k →
    ¬K.secured false σ c T → ¬Disjoint T (R.tails c σ)

theorem Scarce.basicTail (A : C.Scarce S f g m) (hn : ¬C.Drops S f)
    (R : K.WeakRule S f D v₀) : R.basicTail := by
  intro c σ T e k I B
  obtain rfl : e = f := by_contra fun he => A.blank _ I.2.2.1 he k B
  exact R.payTail c σ T _ k I (fun hd => hn ⟨T,k,I,B,hd⟩)

namespace SplitBases
variable (A : C.SplitBases S f g m k l)
include h hi A

theorem offer_full {a q p : ℚ} (B : K.Bid S f J a) (R : K.TailCost S {g,m} q)
    (hd : ∀ π T k, C.Incidence S T f k → C.BasicKey f k → D π T k → J π T k)
    (hp : a + 27/4 * C.sideCount g m + (22+q) ≤ p) :
    ∃ W : K.WeakRule S f D p, W.basicTail := by
  obtain ⟨P,⟨hs,hl⟩,hh,hc⟩ := B
  obtain ⟨Z,hZ,hq⟩ := (tail_crossing K S (A.toScarce.active h).1).union R
  have hz (c σ T e k) (I : C.Incidence S T e k) :=
    hZ c σ T e k (by rw [singleton_union,← A.toScarce.face h]; exact I.2.2.1) I
  refine ⟨⟨P,Z,C.sideList g m,A.toScarce.lights.1,
    fun π c => (hs π c).trans (singleton_subset_iff.mpr A.first),?_,?_,
    fun c σ T e k I _ => hz c σ T e k I,?_⟩,fun c σ T e k I _ => hz c σ T e k I⟩
  · intro π
    obtain ⟨W,hW,hw⟩ := hl π
    exact ⟨W,hW.trans (by decide),hw⟩
  · intro π c σ T e r I H hn
    have he := I.2.2.1
    rw [A.toScarce.face h,mem_insert,mem_insert,mem_singleton] at he
    have ho := (I.at_outer h.feasible hn).1
    rcases he with rfl|rfl|rfl
    · have hb := ho.resolve_right (fun hB => A.no_base h hi hB.2)
      exact .inl (hh π c σ T r I (hd _ _ _ I hb (H rfl hb)) hn)
    · exact .inr (mem_union_left _ (I.option
        (ho.resolve_left (A.blank _ A.second A.fg.symm _))))
    exact .inr (mem_union_right _ (I.option
      (ho.resolve_left (A.blank _ A.last A.fm.symm _))))
  linarith only [hp,hc,hq,A.toScarce.lights.2]

theorem complete (K : C.BlockKit) {Q : Finset (Sym2 V)} (hQ : Q ⊆ C.basicKeys f)
    (hn : C.Drops S f) :
    ∃ W : K.WeakRule S f (C.homeDuty S Q) (86+39/4*Q.card), W.basicTail := by
  obtain ⟨T,p,I,B,hd⟩ := hn
  obtain ⟨hk,hl⟩ := A.necessary h hi I hd
  by_cases hb : 1 ≤ (C.exteriorOptions g).card + (C.exteriorOptions m).card
  case neg =>
    have hg := card_eq_zero.mp (show (C.exteriorOptions g).card = 0 by omega)
    have hm := card_eq_zero.mp (show (C.exteriorOptions m).card = 0 by omega)
    refine A.offer_full h hi (K.cross_bid S (A.toScarce.active h).1)
      (A.closed_tail h hi B hk hl K hg hm) (fun _ _ _ _ _ _ => trivial) ?_
    norm_num [sideCount,hg,hm]
    linarith only [show (0 : ℚ) ≤ Q.card by positivity]
  obtain ⟨q,H,hq⟩ := A.side_price h hi B hk hl K Q.card hb
  have J := (C.shared_outer f k l).incoming ((C.basic_outer f).mono hQ)
    h.feasible K S (A.toScarce.active h).1 (C.shared_small f k l) (39/4)
  refine A.offer_full h hi J H ?_ ?_
  · exact fun _ _ _ I W H => mem_union.mpr (H.imp_left (A.retained_iff h hi I W).mp)
  unfold sideCount
  linarith only [hq]

end SplitBases

namespace ScarceTable
variable (Y : C.ScarceTable)

def normalized := ∀ i, C.Drops i.val (Y.first i) → Y.rate i = .split

end ScarceTable

include h hi in
theorem scarce_tail_table : ∃ Y : C.ScarceTable, Y.normalized := by
  obtain ⟨Z⟩ := scarceTable h C hi
  let rate (i : C.scarceSites) := if C.Drops i.val (Z.first i) then ScarceRate.split else Z.rate i
  have H (i) : C.PriceRow i.val (Z.first i) (Z.second i) (Z.last i) (rate i) := by
    unfold rate
    split
    · rename_i hd
      obtain ⟨_,_,I,_,hu⟩ := hd
      obtain ⟨_,_,A,_⟩ := (Z.face i).certificate h hi I hu
      exact .split _ _ A
    exact Z.row i
  exact ⟨⟨Z.first,Z.second,Z.last,rate,Z.face,H⟩,fun i hd => ite_eq_left hd⟩


end
end Tuza.ColorPlan

