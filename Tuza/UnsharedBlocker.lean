import Tuza.UnsharedAway

/-! # Opposing book and priority duties outside the three contact slots -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W Z : Edges V} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets


def MarkedSide (C : ColorPlan G F) (T : Edges V) (l : Sym2 V) :=
  ∃ e b d s, C.SideBase T l e b d s ∧ s ∈ C.marks

def KeySplit (C : ColorPlan G F) (T : Edges V) (l k : Sym2 V) :=
  ∃ e m r s, C.SplitBases T l e m r s ∧ C.ExteriorOption e r ∧ C.ExteriorOption m s ∧
    (k = r ∨ k = s)

namespace PriorityJoin
variable (A : C.Giant S f g m a r i) (U : C.SideBase S f p b d t)
    (ho : t ∉ extended G F) (J : C.PriorityJoin S T f l k)

include h J in
theorem scarce_blank (hT : T ∈ C.scarceSites) : C.NoBasicOff T l := by
  have hh : {l,f,k} ∈ C.basicTriangles l :=
    C.mem_basicTriangles.mpr ⟨J.flip.contact,f,C.single_nonbase h.feasible J.left J.first,
      k,J.outer,rfl⟩
  rintro e he hn s ⟨hs,q,hq,ht⟩
  have ht' := C.mem_basicTriangles.mpr ⟨ht,q,hq,s,hs,rfl⟩
  rw [((mem_filter.mp hT).2.2 e he l J.second hn).resolve_right
    (nonempty_iff_ne_empty.mp ⟨_,hh⟩)] at ht'
  exact notMem_empty _ ht'

include h hi A U ho J

theorem giant_fan (hr : k ≠ r) (ht : k ≠ t)
    (H : C.FanPriority T l) (E : C.NoBasicOff T l) :
    C.MarkedSide T l ∨ C.KeySplit T l k := by
  by_cases hm : C.MarkedSide T l
  · exact .inl hm
  have ex {e s : Sym2 V} (he : e ∈ T) (hne : e ≠ l) (B : C.BaseKey e s) :
      C.ExteriorOption e s := by
    obtain ⟨_,_,_,Y,hy⟩ := B.as_side he hne
    have h₀ := Y.red.resolve_right (fun h => hm ⟨_,_,_,_,Y,h⟩)
    rcases hy with ⟨_,rfl⟩|⟨i,hi,_,hm⟩
    · exact ⟨h₀,B⟩
    exact False.elim (h₀ (C.block_subset_extended hi hm))
  cases H with
  | double he heg hd =>
    obtain ⟨x,y,hx,hy,hn⟩ := hd
    exact False.elim (J.giant_no_BC h hi A U hr ht
      ⟨E,_,he,heg,x,y,ex he heg hx,ex he heg hy,hn⟩)
  | mixed _ hf _ hfg _ hb h₀ htr =>
    exact False.elim (E _ hf hfg _ ⟨h₀,_,hb.nonbase,htr⟩)
  | @both e n x y he hf heg hfg hef hx hy =>
    have X := ex he heg hx
    have Y := ex hf hfg hy
    by_cases hn : x = y
    · subst y
      exact False.elim (J.giant_no_P h hi A U ho
        ⟨E,_,he,_,hf,heg,hfg,hef,_,X,Y⟩)
    have B : C.SplitBases T l e n x y :=
      ⟨⟨J.right,J.second,he,hf,heg.symm,hfg.symm,hef,E⟩,hx,hy,hn⟩
    refine .inr ⟨_,_,_,_,B,X,Y,?_⟩
    by_contra! hne
    have hd := B.dispense h (C.single_nonbase h.feasible J.left J.first)
      J.flip.contact J.outer hne.1 hne.2
    rw [insert_comm] at hd
    exact A.guard_addition h hi (J.common h.feasible) J.outer hd U.edge U.other (U.exterior ho)

theorem giant_book (B : C.KMember T l e n q s j)
    (hn : {l,f,k} ∉ C.longObligations l s) :
    {f,l,k} ∈ C.slotContacts S f r d t ∨ (C.OriginalShort T l e ∧ s = t ∧ s ≠ k) := by
  have hno : ¬ C.Obligation l s {f,l,k} := fun hh =>
    hn (mem_union_left _ (mem_obligations.mpr (by rw [insert_comm]; exact hh)))
  have Y := B.toShortSpoke.endpoint_of_lists h B.face B.gap J (.inl hno)
  exact (J.slot_or_original h hi A U B.toShortSpoke ho Y).imp_right
    fun H => ⟨H.1,H.2,J.not_obligated h hno⟩
end PriorityJoin
end
end Tuza.ColorPlan
