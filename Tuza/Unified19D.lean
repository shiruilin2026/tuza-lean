import Tuza.Unified19Bills
import Tuza.Unified21Route

/-! # A D' contribution compatible with an arbitrary mixed ticket register

The marked case spends the full eleven units on tails. This makes the
purchase independent of the block kit and hence available to the late
joint account. On heads the block mark suffices.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests (crossing act)
open Tickets (mass)
namespace RegularIndex
variable {X : C.RegularIndex}

structure MainD19 (X : C.RegularIndex) (S : Edges V) where
  long : Sym2 V
  short : Sym2 V
  last : Sym2 V
  red : Sym2 V
  opposite : Sym2 V
  face : C.ThirdGrowth S long short last red
  basic : C.Primary short opposite red
  empty : C.fullTriangles last = ∅
  small : (C.baseTriangles short).card ≤ 1
  marked : ¬ ∃ b d t, C.SideBase S long short b d t ∧ t ∉ extended G F
  dest : X.mainGroup
  partner : opposite ∈ dest.val

namespace MainD19
variable (D : X.MainD19 S) (K : C.BlockKit)

theorem main_single : {D.dest.val} ∈ F := by
  obtain ⟨i,_,he⟩ := mem_image.mp (X.main_sub D.dest.property)
  rw [← he]
  exact X.entry_single i

def request : C.KRequest19 X.mainGroup :=
  ⟨S,⟨D.dest.val,mem_union_right _ D.dest.property⟩,D.short,D.opposite,D.red,D.face.single,D.main_single,
    D.face.second,D.partner,D.basic.outer,D.basic.triangle⟩

include h

theorem add_mark :
    ∃ Y : C.MarkBuy, (∀ σ c, Y true σ c = ∅) ∧ markBill (C := C) Y ≤ 11 ∧
      ∀ (K : C.BlockKit) b σ c T, T ∈ C.baseTriangles D.short → ¬K.secured b σ c T →
        ¬Disjoint T (Y b σ c) := by
  by_cases he : C.baseTriangles D.short = ∅
  · exact ⟨fun _ _ _ => ∅,fun _ _ => rfl,by norm_num [markBill],by simp [he]⟩
  obtain ⟨T,ht⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨hh,q,d,t,H,hr,rfl⟩ := C.mem_baseTriangles.mp ht
  have hm : t ∈ C.marks := hr.resolve_left fun ho =>
    D.marked ⟨q,d,t,⟨D.face.second,D.face.fg.symm,hh,H,hr⟩,ho⟩
  let Z (c : V → Bool) := if act D.short q c then ({D.short} : Edges V) else ∅
  refine ⟨fun b _ c => if b then ∅ else Z c,fun _ _ => rfl,?_,?_⟩
  · have hc : (𝔼 c, ((Z c).card : ℚ)) = 1/4 := by
      rw [← Tuza.Requests.activation hh]
      refine expect_congr rfl fun c _ => ?_
      by_cases hc : act D.short q c <;> simp [Z,hc,Credits.bit]
    norm_num [markBill,hc]
  intro K b σ c T hT hu hd
  obtain rfl := card_le_one.mp D.small T hT _ ht
  have ha := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible D.face.single D.face.second)
    (H.blue h.feasible)
  cases b
  · exact disjoint_left.mp hd (by simp : D.short ∈ _) (by simp [Z,ha])
  exact hu ⟨t,by simp,.inr (K.paid_head h.feasible σ hm (Tuza.Requests.red_same hh c ha))⟩

theorem solo : LatePair.Solo C S {D.request.contact} 69 1 := by
  obtain ⟨Y,hy,hp,hY⟩ := D.add_mark h
  refine ⟨TicketSite.nil C D.face.single,fun b σ c => longCross D.long c ∪ Y b σ c,_,
    fun j => False.elim (notMem_empty _ j.property),MarkBound.exact_size ?_,?_,?_⟩
  · intro σ
    refine ((Cut.Reads.same D.long).by_one _ ?_).mono (by decide)
    intro c t hh
    cases ht : Cut.same t D.long <;> simp [hy,longCross,crossing,hh,ht]
  · rw [C.tally_exact,TicketSite.nil_fee,Rat.cast_zero,add_zero]
    have he := h.feasible.occupied_edges (IsFeasible.single_sub D.face.single D.face.first)
    have hb := MarkBuy.union_bound (C := C) (fun _ _ => longCross D.long) Y
    rw [longCross_bill C he] at hb
    exact (Rat.cast_le (K := ℝ) |>.mpr (hb.trans (add_le_add le_rfl hp))).trans (by norm_num)
  intro K b σ c T e k I hn hd
  rcases D.face.location h I.2.2.1 with he|he|he
  · subst e
    have hc : crossing D.long c := (I.unpaid hn).1
    exact False.elim (disjoint_left.mp hd I.demand_mem (mem_union_left _ (by simp [longCross,hc])))
  · subst e
    by_cases ht : T ∈ C.basicTriangles D.short
    · exact .inr (mem_singleton.mpr (D.face.short_basic D.basic ht))
    obtain ⟨_,_,_,J,rfl⟩ := D.face.actual_short (mem_sdiff.mpr ⟨I.full,ht⟩)
    exact False.elim (hY K b σ c _ J.member hn (hd.mono_right subset_union_right))
  subst e
  exact False.elim (notMem_empty T (D.empty ▸ I.full))


end MainD19
end RegularIndex

end
end Tuza.ColorPlan

