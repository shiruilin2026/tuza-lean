import Tuza.Direct16Witness
import Tuza.UnsharedUniform
import Tuza.LateExclusion

/-! ## §16. Exclusions at incoming requests

The two-exterior case on the long arm is tested at the actual red.
Only the mate of the spoke is a recipient in that case. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


def Intake16 (C : ColorPlan G F) (S : Edges V) (f r : Sym2 V) : Prop :=
  ∃ e, C.DoubleLinked S f e ∨ C.MultipleHigh S f e r

namespace Intake16
variable (D : Intake16 C S f r) (J : C.PriorityJoin S T f g r)
include D

theorem flank : ∃ e ∈ S, e ≠ f ∧ Two (C.ExteriorOption e) := by
  obtain ⟨e,H|H⟩ := D
  · obtain ⟨a,b,ha,hb,hne⟩ := H.both
    exact ⟨e,H.second,H.diff,a,b,ha.2,hb.2,hne⟩
  refine ⟨e,H.edge,H.other,?_⟩
  rcases H.many with ⟨a,b,_,ha,hb,_,hn,_⟩|⟨hl,_⟩
  · exact ⟨a,b,ha,hb,hn⟩
  exact hl

theorem not_rigid : ¬C.DuoRigid S f r := by
  obtain ⟨e,he,hd,ho⟩ := D.flank
  exact fun H => H.no_two he hd ho

include J h hi
theorem rigid : C.DuoRigid T g r := by
  obtain ⟨e,H|H⟩ := D
  · exact H.rigid h hi J
  exact fun _ _ _ B hs hb => H.book_red h hi J B hs hb

theorem protectedAt : C.DuoProtected T g r := (D.rigid h hi J).protectedAt h J.flip

theorem indispensable : ¬ C.Dispensable T {f,g,r} := by
  obtain ⟨e,H|H⟩ := D
  · intro hd
    obtain ⟨a,b,ha,hb,hn⟩ := H.both
    have hc : 2 ≤ (C.baseTriangles f).card := by
      have ho : 2 ≤ (C.exteriorOptions f).card := one_lt_card_iff.mpr
        ⟨a,b,mem_exteriorOptions.mpr ha.1,mem_exteriorOptions.mpr hb.1,hn⟩
      rw [card_exteriorOptions J.left H.first] at ho
      exact ho.trans (card_le_card (filter_subset ..))
    have hh := (J.common h.feasible).guard_multiple h hi J.outer hd H.second H.diff hc
    have hh' : C.exteriorOptions e = ∅ := by
      rw [←card_eq_zero,card_exteriorOptions J.left H.second,hh,card_empty]
    exact notMem_empty _ (hh' ▸ mem_exteriorOptions.mpr ha.2)
  exact H.indispensable h hi J

theorem not_intake : ¬Intake16 C T g r := fun H => H.not_rigid (D.rigid h hi J)

theorem no_L (U : C.PriorityL T g k t) : False := by
  obtain ⟨e,he,hd,ho⟩ := D.flank
  obtain ⟨s,hs,hn⟩ := ho.avoid r
  exact hn (J.flip.force_L_red h hi U he hd hs)

theorem no_K : ¬shortLaw C T g f r := no_short_rule h (D.rigid h hi J) J.flip

theorem giant {a m s : Sym2 V} {j : PageGroup (Sym2 V)} (U : C.Giant T g e m a s j) :
    s = r ∧ C.MarkedAdditions T g := by
  have H := D.rigid h hi J
  have he := H _ _ _ (U.side h.feasible) U.outer (.inl U.ordinary)
  refine ⟨he,?_⟩
  intro p q d l B
  exact B.red.resolve_left fun hl => (J.issued_option h U he B hl).1
    (H _ _ _ B.contact hl (.inr ⟨_,B.call⟩))

theorem no_giant {j : Fin (singleCount F)} (X : C.RegularIndex)
    (ht : T = X.entry j) : ¬X.GiantLong j g := by
  subst T
  rintro ⟨_,_,_,_,_,_,_,_,_,U,B,ho,_⟩
  have hh := (D.giant h hi J U).2 B
  obtain ⟨j,hj,hz⟩ := C.inBlock _ hh
  exact ho (C.block_subset_extended hj hz)

theorem duty {o : Offer} (U : C.DraftDuty T {f,g,r} o) : o = .relaxed :=
  (U.witness h J.flip rfl (J.common h.feasible).ne.symm).resolve_right
    (fun hn => hn (D.rigid h hi J))

end Intake16

variable (J : C.PriorityJoin (X.entry i) S f g r)
include h hi J

theorem intake16 (ht : {f,g,r} ∈ A.receive16) : Intake16 C (X.entry i) f r := by
  have hb := (J.incidence h.feasible).basic (J.basic h.feasible)
  by_cases hl : A.Linked
  · have H : C.DoubleLinked (X.entry i) A.long A.short := by
      rw [A.atSite]; exact A.sizes.double h hi hl
    rcases A.side16 (J.incidence h.feasible) with rfl|rfl
    · exact ⟨_,.inl H.flip⟩
    exact ⟨_,.inl H⟩
  have hm : {f,g,r} ∈ C.basicTriangles A.long ∧
      (3 ≤ A.y16 ∨ 2 ≤ A.y16 ∧ C.BasicKey A.short r) := by
    unfold receive16 at ht
    rw [ite_eq_right hl] at ht
    split at ht
    · exact ⟨ht,.inl (by assumption)⟩
    split at ht
    · rename_i h₀
      exact ⟨(mem_filter.mp ht).1,.inr ⟨h₀.2.ge,A.key16 J ht⟩⟩
    exact (notMem_empty _ ht).elim
  have hf : f = A.long := (A.side16 (J.incidence h.feasible)).resolve_left fun he =>
    disjoint_left.mp (A.sides_disjoint h) hm.1 (he ▸ hb)
  subst f
  exact ⟨A.short,.inr (MultipleHigh.from_count J.left (A.arms h).2.1 (A.arms h).2.2
    A.bare16 hm.2)⟩

theorem opponent16 (ht : {f,g,r} ∈ A.ask16) (H : Intake16 C S g r) :
    A.limit16 {f,g,r} = 12 :=
  A.twelve16 h hi J ht (.of_rigid (H.rigid h hi J.flip))

theorem rigid16 (ht : {f,g,r} ∈ A.receive16) : C.DuoRigid S g r :=
  (A.intake16 h hi J ht).rigid h hi J

theorem disjoint16 (ht : {f,g,r} ∈ A.receive16) {j : Fin (singleCount F)}
    (B : X.MultipleRow j) (hb : S = X.entry j) : {g,f,r} ∉ B.receive16 := by
  subst S
  intro hm
  exact (A.intake16 h hi J ht).not_intake h hi J (B.intake16 h hi J.flip hm)

theorem large16 (ht : {f,g,r} ∈ A.ask16) (hd : C.DuoLarge S g ∨ C.DuoDouble S) :
    A.limit16 {f,g,r} = 12 :=
  A.twelve16 h hi J ht (.of_rigid (duo_rigid h hi J.flip hd).2)


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
