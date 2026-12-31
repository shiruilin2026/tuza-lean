import Tuza.PagePolicy
import Tuza.TeamSelection

/-! # The B exception at a long M designation uses the actual §20 order -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)
open Credits.Priority (key wins_pair)
variable (K : C.BlockKit) {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (Y : C.ScarceTable)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}


def priorityRule (D : Finset (Edges V)) (π : Order V) : GroupLaw V :=
  fun S e f _ => S ∈ C.scarceSites ∧ C.FanPriority S e ∧
    ∀ i ∈ X.outsideSites, X.entry i ∉ D → f ∈ X.entry i → C.AtM (X.entry i) f →
      ¬ key π f < key π e

def bookRule (L : C.KLabels D) (ρ : PageDraw V) : GroupLaw V :=
  fun S e f r => S ∈ D ∧ shortLaw C S e f r ∧
    ∃ j ∈ books (F \ C.B), L.spoke S ∈ support j ∧ shortPage j (L.spoke S) ρ

def combinedRule (L : C.KLabels D) (w : JointDraw V) : GroupLaw V :=
  fun S e f r => X.priorityRule D w.1 S e f r ∨ bookRule L w.2 S e f r

def allRule (L : C.KLabels D) (w : JointDraw V) : GroupLaw V :=
  fun S e f r => fanLaw C S e f r ∨ X.combinedRule L w S e f r

include h

theorem M_bid (J : C.PriorityJoin S (X.entry i) e f r) (H : C.ExteriorOption g r)
    (hi' : i ∈ X.outsideSites) (hout : X.entry i ∉ D) :
    f ∈ L.bids M ∅ X P S e g := by
  refine mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,_,J,H⟩,?_⟩)
  intro hp
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨z,_,hz⟩ := (mem_filter.mp hp).2
    exact (mem_sdiff.mp hi').2 ((X.away h hz J.second) ▸ z.property)
  obtain ⟨W,hw,rfl⟩ := mem_image.mp (mem_inter.mp hp).1
  obtain ⟨_,_,B⟩ := L.valid W (L.ask_sub M ∅ hw)
  have he : X.entry i = W := singleton_injective (h.feasible.owner J.right B.single
    (show L.long W ∈ support {X.entry i} by simpa using J.second) (by simpa using B.first))
  exact hout (he.symm ▸ L.ask_sub M ∅ hw)

include hi

theorem M_wins (J : C.PriorityJoin S (X.entry i) e f r)
    (A : C.AtM (X.entry i) f)
    (H : C.Stalled S e g (L.bids M ∅ X P S e g) π {e,f,r} r)
    (hi' : i ∈ X.outsideSites) (hout : X.entry i ∉ D) :
    ¬ key π f < key π e := by
  obtain ⟨_,_,_,_,B⟩ := A
  rcases H with H|⟨t,H,_⟩|⟨U,hU⟩
  · exact False.elim (J.M_no_P h hi B H)
  · exact False.elim (J.M_no_L h hi B H)
  obtain ⟨hopt,hn⟩ := J.M_shared h hi B U.empty U.edge U.other U.two
  have hc : (C.exteriorOptions g).card ≤ 2 := by
    rw [card_exteriorOptions J.left U.edge,← hn]
    exact card_le_card fun _ he => (mem_exteriorBases.mp he).1
  intro hp
  exact (hU.resolve_left (by omega))
    ⟨_,mem_filter.mpr ⟨X.M_bid h P L M J hopt hi' hout,hp⟩,by simp⟩

theorem order_rule (a : C.scarceSites)
    (J : C.PriorityJoin a.val T (Y.first a) f r)
    (hd : ¬C.Dispensable a.val {Y.first a,f,r}) (hk : r ∉ Y.freeTests a)
    (hn : ¬Y.obligation L M ∅ X P Y.freeTests a π {Y.first a,f,r} r) :
    X.priorityRule D π a.val (Y.first a) f r := by
  refine ⟨a.property,Y.omitted_priority h a J hk,?_⟩
  intro i hi' hout hf A
  have he : T = X.entry i := singleton_injective (h.feasible.owner J.right (X.entry_single i)
    (show f ∈ support {T} by simpa using J.second) (by simpa using hf))
  subst T
  have hA := ((Y.row a).stalled h hi (Y.face a) J (Y.freeTests a) _ π hn).resolve_left hd
  exact X.M_wins h hi P L M J A hA.2 hi' hout

end
end Tuza.ColorPlan.RegularIndex
