import Tuza.ShortConsent

/-! # A direct estimate when the only possible addition is marked -/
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

variable {d p q l m a : Sym2 V}

include h hi

theorem short_marked (A : C.ThirdGrowth (X.entry i) e f g r)
    (hg : C.fullTriangles g = ∅) (hb : (C.baseTriangles f).card ≤ 1)
    (B : C.Primary f p r) (hp : SinglePartner F (X.entry i) {f,p,r})
    (hn : ¬ ∃ b d t, C.SideBase (X.entry i) e f b d t ∧ t ∉ extended G F)
    (hr : X.ScarceOpposite i) : X.MarkClaim K P D L i 86 := by
  obtain ⟨Q,Y,hq,hY⟩ := X.basic_order h hi P D B A.second
  obtain ⟨Z,hz,hZ⟩ := X.short_reserve h K A hb hn
  let V' : C.MarkBuy := fun _ _ => longCross e
  let F' : C.MarkBuy := fun b σ c => V' b σ c ∪ Z b σ c
  let W (s : Draw (ContactIndex V)) : C.MarkBuy := fun b σ c => F' b σ c ∪ Y b s c
  refine ⟨TicketSite.nil C A.single,fun _ => Q,fun _ => W,?_,?_,
    fun j => False.elim (notMem_empty _ j.property)⟩
  · have he := h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first)
    have hn' : markBill (C := C) F' ≤ 58 + 11/2 := by
      refine (MarkBuy.union_bound V' Z).trans (add_le_add ?_ hz)
      exact (longCross_bill C he).le
    have hu := expect_le_expect (s := univ) fun s _ =>
      MarkBuy.union_bound (C := C) F' (fun b _ c => Y b s c)
    rw [expect_add_distrib,Fintype.expect_const,mark_splits (C := C)] at hu
    have hu' := (Rat.cast_le (K := ℝ)).mpr (hu.trans (add_le_add hn' le_rfl))
    push_cast at hu'
    rw [Fintype.expect_const,TicketSite.nil_fee,Rat.cast_zero,add_zero]
    unfold W
    linarith only [hu',hq]
  intro w b σ c s T a k I hd hu hh
  have hW : Disjoint T (F' b σ c) := hh.mono_right subset_union_left
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · have hm : a ∈ T := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := I; simp
    have hx : crossing a c := (I.unpaid hu).1
    exact False.elim (disjoint_left.mp hW hm (mem_union_left _ (by simp [V',longCross,hx])))
  · by_cases ht : T ∈ C.basicTriangles a
    · obtain rfl := A.short_basic B ht
      have hy := hY K b σ c s hu (hh.mono_right subset_union_right)
      rcases X.outer_obligation h D L (w := w) I hp (.inl hy) with ⟨rfl,j,J⟩|H
      · exact .inl ⟨rfl,⟨_,hr I hd J⟩,J.2.2.2⟩
      exact .inr (.inr H)
    obtain ⟨_,_,_,J,rfl⟩ := A.actual_short (mem_sdiff.mpr ⟨I.full,ht⟩)
    exact False.elim (hZ b σ c _ J.member hu (hW.mono_right subset_union_right))
  exact False.elim (notMem_empty T (hg ▸ I.full))

end
end Tuza.ColorPlan.RegularIndex
