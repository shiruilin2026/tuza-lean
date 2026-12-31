import Tuza.UnsharedFund
import Tuza.NetEstimate

/-! # Simultaneous draws at the boundary of a set of giant sites -/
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

abbrev CoinSet (F : GroupFamily (Sym2 V)) := Draw (Fin (singleCount F))

def UTie (i j : Fin (singleCount F)) (T : Edges V) :=
  i ∈ X.uSites ∧ j ∉ X.uSites ∧ ∃ f g r, C.PriorityJoin (X.entry i) (X.entry j) f g r ∧
    T = {f,g,r}

def oriented (i : Fin (singleCount F)) (T : Edges V) (z : Fin 72) :=
  if X.splitSide i T then z else z.rev

theorem twice_oriented (i : Fin (singleCount F)) (T : Edges V) (z : Fin 72) :
    X.oriented i T (X.oriented i T z) = z := by
  unfold oriented
  split <;> simp

def sweepDraw (v : CoinSet F) (s : Draw (ContactIndex V)) (T : Edges V) : Fin 72 :=
  if ht : ∃ i, ∃ j, X.UTie i j T then X.oriented ht.choose T (v ht.choose) else s T

def localSwap (j : Fin (singleCount F)) (z : CoinSet F × Draw (ContactIndex V)) :
    CoinSet F × Draw (ContactIndex V) :=
  (fun i => if ht : ∃ T, X.UTie i j T then X.oriented i ht.choose (z.2 ht.choose) else z.1 i,
   fun T => if ht : ∃ i, X.UTie i j T then X.oriented ht.choose T (z.1 ht.choose) else z.2 T)

include h

theorem tie_contact (H : X.UTie i j T) (H' : X.UTie i j U) : T = U := by
  obtain ⟨hu,_,f,g,r,J,rfl⟩ := H
  obtain ⟨_,_,e,l,k,Y,rfl⟩ := H'
  obtain ⟨_,a,A⟩ := mem_filter.mp hu
  have he : f = e := (X.joined_long h A J.flip).trans (X.joined_long h A Y.flip).symm
  subst e
  obtain ⟨rfl,rfl⟩ := J.fixed_contact h Y
  rfl

theorem tie_observer {l : Fin (singleCount F)} (H : X.UTie i j T) (hl : l ∉ X.uSites)
    (I : C.Incidence (X.entry l) T e k) : l = j := by
  obtain ⟨hu,hj,f,g,r,J,rfl⟩ := H
  have Y := (J.common h.feasible).at_first h.feasible (.inl ⟨J.outer,rfl⟩)
  exact X.other_unique h Y (X.incident_meets I) (fun hh => hl (hh.symm ▸ hu))
    (not_disjoint_iff.mpr ⟨g,by simp,J.second⟩) (fun hh => hj (hh.symm ▸ hu))

theorem tie_owner {l m : Fin (singleCount F)} (H : X.UTie i j T) (H' : X.UTie l m T) :
    i = l := by
  obtain ⟨hu,hj,f,g,r,J,rfl⟩ := H
  have Y := (J.common h.feasible).swap.at_first h.feasible (.inl ⟨J.outer,rfl⟩)
  rw [insert_comm] at Y
  obtain ⟨hl,_,e,a,t,W,he⟩ := H'
  exact X.other_unique h Y (not_disjoint_iff.mpr ⟨f,by simp,J.first⟩)
    (fun hh => hj (hh ▸ hu)) (not_disjoint_iff.mpr ⟨e,by rw [he];simp,W.first⟩)
    (fun hh => hj (hh ▸ hl))

theorem draw_left (H : X.UTie i j T) (z : CoinSet F × Draw (ContactIndex V)) :
    (X.localSwap j z).1 i = X.oriented i T (z.2 T) := by
  have he : ∃ T, X.UTie i j T := ⟨T,H⟩
  simp only [localSwap,dite_eq_left he,X.tie_contact h he.choose_spec H]

theorem draw_right (H : X.UTie i j T) (z : CoinSet F × Draw (ContactIndex V)) :
    (X.localSwap j z).2 T = X.oriented i T (z.1 i) := by
  have he : ∃ i, X.UTie i j T := ⟨i,H⟩
  simp only [localSwap,dite_eq_left he,X.tie_owner h he.choose_spec H]

theorem local_invol (j : Fin (singleCount F)) : Function.Involutive (X.localSwap j) := by
  intro z
  apply Prod.ext
  · funext i
    by_cases he : ∃ T, X.UTie i j T
    · obtain ⟨T,H⟩ := he
      rw [X.draw_left h H,X.draw_right h H,X.twice_oriented]
    simp only [localSwap,dite_eq_right he]
  funext T
  by_cases he : ∃ i, X.UTie i j T
  · obtain ⟨i,H⟩ := he
    rw [X.draw_right h H,X.draw_left h H,X.twice_oriented]
  simp only [localSwap,dite_eq_right he]

theorem sweepDraw_tie (H : X.UTie i j T) (v : CoinSet F) (s : Draw (ContactIndex V)) :
    X.sweepDraw v s T = X.oriented i T (v i) := by
  have he : ∃ i, ∃ j, X.UTie i j T := ⟨i,j,H⟩
  obtain ⟨l,hl⟩ := he.choose_spec
  simp only [sweepDraw,dite_eq_left he,X.tie_owner h hl H]

theorem sweepDraw_here (hj : j ∉ X.uSites) (I : C.Incidence (X.entry j) T e k)
    (v : CoinSet F) (s : Draw (ContactIndex V)) :
    X.sweepDraw v s T = (X.localSwap j (v,s)).2 T := by
  by_cases he : ∃ i, ∃ j, X.UTie i j T
  · obtain ⟨i,l,H⟩ := he
    obtain rfl := X.tie_observer h H hj I
    rw [X.sweepDraw_tie h H,X.draw_right h H]
  have hn : ¬ ∃ i, X.UTie i j T := fun ⟨i,H⟩ => he ⟨i,j,H⟩
  simp [sweepDraw,localSwap,he,hn]

end
end Tuza.ColorPlan.RegularIndex
