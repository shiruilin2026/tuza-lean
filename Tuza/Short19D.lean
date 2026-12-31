import Tuza.Short19Z
import Tuza.ShortConsent

/-! # Collectively paid D' requests with an absent or marked additional contact -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests (crossing)

structure D19Site (C : ColorPlan G F) (S : Edges V) where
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
  dest : C.scarceSites
  partner : opposite ∈ dest.val

namespace D19Site
variable (D : C.D19Site S) (K : C.BlockKit)

def request : C.Short19Request :=
  ⟨S,D.dest,D.short,D.opposite,D.red,D.face.single,(mem_filter.mp D.dest.property).2.1.1,
    D.face.second,D.partner,D.basic.outer,D.basic.triangle⟩

include h
theorem addition :
    ∃ Y : C.MarkBuy, (∀ σ c, Y true σ c = ∅) ∧ markBill (C := C) Y ≤ 11/2 ∧
      ∀ b σ c T, T ∈ C.baseTriangles D.short → ¬K.secured b σ c T → ¬Disjoint T (Y b σ c) := by
  by_cases he : C.baseTriangles D.short = ∅
  · exact ⟨fun _ _ _ => ∅,fun _ _ => rfl,by norm_num [markBill],by simp [he]⟩
  obtain ⟨T,ht⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨hh,q,d,t,H,hr,rfl⟩ := C.mem_baseTriangles.mp ht
  have hm : t ∈ C.marks := hr.resolve_left fun ho =>
    D.marked ⟨q,d,t,⟨D.face.second,D.face.fg.symm,hh,H,hr⟩,ho⟩
  refine ⟨fun b σ c => if b then ∅ else K.payMark D.short q t (fun _ => True) σ c,fun _ _ => rfl,?_,?_⟩
  · simpa [markBill] using K.grouped_mark h.feasible hh hm
  intro b σ c T hT hu hd
  obtain rfl := card_le_one.mp D.small T hT _ ht
  have ha := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible D.face.single D.face.second) (H.blue h.feasible)
  have ho : t ∉ K.buy b σ c := fun h' => hu ⟨t,by simp,.inr h'⟩
  cases b
  · exact disjoint_left.mp hd (by simp : D.short ∈ _)
      ((K.mark_hits (s := t) (P := fun _ => True) trivial ha).resolve_left ho)
  exact ho (K.paid_head h.feasible σ hm (Tuza.Requests.red_same hh c ha))

theorem payment :
    ∃ Y : C.MarkBuy, C.MarkBound Y (fun b σ c => (Y b σ c).card) 19 1 ∧
      C.tallyWeight (fun b σ c => (Y b σ c).card) ≤ 127/2 ∧
      ∀ b σ c T e k, C.Incidence S T e k → ¬K.secured b σ c T →
        Disjoint T (Y b σ c) → D.request.contact = T := by
  obtain ⟨Y,hy,hp,hY⟩ := D.addition h K
  refine ⟨fun b σ c => longCross D.long c ∪ Y b σ c,?_,?_,?_⟩
  · refine (MarkBound.exact_size (d := 2) ?_).relax (by decide) le_rfl
    intro σ
    exact (Cut.Reads.same D.long).by_one _ fun c t hh => by cases ht : Cut.same t D.long <;> simp [hy,longCross,crossing,hh,ht]
  · rw [C.tally_exact]
    have he := h.feasible.occupied_edges (IsFeasible.single_sub D.face.single D.face.first)
    have hb := MarkBuy.union_bound (C := C) (fun _ _ => longCross D.long) Y
    rw [longCross_bill C he] at hb
    have hu := hb.trans (add_le_add le_rfl hp)
    exact (Rat.cast_le (K := ℝ) |>.mpr hu).trans (by norm_num)
  intro b σ c T e k I hn hd
  rcases D.face.location h I.2.2.1 with he|he|he
  · subst e
    have hc : crossing D.long c := (I.unpaid hn).1
    exact False.elim (disjoint_left.mp hd I.demand_mem (mem_union_left _ (by simp [longCross,hc])))
  · subst e
    by_cases ht : T ∈ C.basicTriangles D.short
    · exact (D.face.short_basic D.basic ht).symm
    obtain ⟨_,_,_,J,rfl⟩ := D.face.actual_short (mem_sdiff.mpr ⟨I.full,ht⟩)
    exact False.elim (hY b σ c _ J.member hn (hd.mono_right subset_union_right))
  subst e
  exact False.elim (notMem_empty T (D.empty ▸ I.full))

end D19Site

end
end Tuza.ColorPlan

