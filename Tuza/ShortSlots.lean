import Tuza.DoubleIssued
import Tuza.Unshared

/-! # Organizing the one-addition duties by the opposing single (§15)

Index actual slots by the receiver. Fixed contact uniqueness ensures
that this counts every permission without duplicating one receiver.
-/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


def slotSites (C : ColorPlan G F) (S : Finset (Sym2 V)) (f r d l : Sym2 V) :=
  (triangles G).filter fun T =>
    ∃ g t, C.PriorityJoin S T f g t ∧ {f,g,t} ∈ C.slotContacts S f r d l

theorem PriorityJoin.slot_site (W : C.PriorityJoin S T f g t)
    (hf : IsFeasible (triangles G) F) (hw : {f,g,t} ∈ C.slotContacts S f r d l) :
    T ∈ C.slotSites S f r d l := mem_filter.mpr
  ⟨(hf.valid _ W.right).subset (mem_singleton_self _),_,_,W,hw⟩

theorem PriorityJoin.common (W : C.PriorityJoin S T f g t)
    (hf : IsFeasible (triangles G) F) : C.CommonContact S T f g t :=
  ⟨W.left,W.right,fun hh => disjoint_left.mp (W.separate hf) W.first (hh ▸ W.first),
    W.first,W.second,.inl W.outer,W.contact⟩

theorem PriorityJoin.unique_site (J : C.PriorityJoin S T f g t)
    (H : C.PriorityJoin S R f g s) (hf : IsFeasible (triangles G) F) :
    T = R := singleton_injective (hf.owner J.right H.right
      (by simpa using J.second : g ∈ support {T}) (by simpa using H.second))

include h in
theorem slotSites_count :
    (C.slotSites S f r d l).card ≤ C.longSlots f r d l := by
  let D := C.slotSites S f r d l
  have aux (T) (hT : T ∈ D) := (mem_filter.mp hT).2
  choose g t J hg using aux
  let W := fun T => if hT : T ∈ D then ({f,g T hT,t T hT} : Finset _) else ∅
  refine le_trans (card_le_card_of_injOn W ?_ ?_) (slotContacts_bound (C := C)
    (S := S) (f := f) (r := r) (d := d) (l := l) h)
  · intro T ht
    change T ∈ D at ht
    change W T ∈ C.slotContacts S f r d l
    simpa only [W,dite_eq_left ht] using hg T ht
  intro T ht R hr he
  change T ∈ D at ht
  change R ∈ D at hr
  simp only [W,dite_eq_left ht,dite_eq_left hr] at he
  have H := J T ht
  have K := J R hr
  have aux : g T ht ∈ ({f,g R hr,t R hr} : Finset _) := by rw [← he]; simp
  rw [mem_insert,mem_insert,mem_singleton] at aux
  have hn : g T ht ≠ f :=
    fun hh => disjoint_left.mp (H.separate h.feasible) H.first (hh ▸ H.second)
  have ho := ne_of_mem_of_not_mem (mem_union_left (supplement G F)
    (IsFeasible.single_sub H.right H.second)) K.outer
  have hq := (aux.resolve_left hn).resolve_right ho
  rw [hq] at H
  exact H.unique_site K h.feasible

include h in
/-- For any remaining set of sites choose all required comparisons. -/
theorem slotTests {D : Finset (Finset (Sym2 V))} (hd : D ⊆ C.slotSites S f r d l) :
    ∃ B, C.Tests f B ∧ f ∉ B ∧ B.card ≤ D.card ∧
      ∀ T ∈ D, ∀ g t, C.PriorityJoin S T f g t → g ∈ B := by
  have aux (T : D) := (mem_filter.mp (hd T.property)).2
  choose g t J _ using aux
  let B := D.attach.image g
  refine ⟨B,?_,?_,card_image_le.trans (by simp),?_⟩
  · intro e he
    obtain ⟨T,_,rfl⟩ := mem_image.mp he
    exact ⟨C.single_edge_blue h.feasible (J T).right (J T).second,_,.inl (J T).outer,(J T).contact⟩
  · intro hf
    obtain ⟨T,_,he⟩ := mem_image.mp hf
    exact disjoint_left.mp ((J T).separate h.feasible) (J T).first (he ▸ (J T).second)
  intro T ht a b H
  exact mem_image.mpr ⟨⟨T,ht⟩,mem_attach _ _,((J _).fixed_contact h H).1⟩

namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans)
def outerNeighbors (S : Finset (Sym2 V)) (f : Sym2 V) :=
  (univ : Finset X.sites).filter fun z => ∃ g t, C.PriorityJoin S (X.single z) f g t

theorem outerNeighbor_site {z : X.sites} (hz : z ∈ X.outerNeighbors S f)
    (hf : IsFeasible (triangles G) F) :
    ∃ g t, C.CommonContact S (X.single z) f g t := by
  obtain ⟨g,t,H⟩ := (mem_filter.mp hz).2
  exact ⟨g,t,H.common hf⟩

def regSlots (S : Finset (Sym2 V)) (f r d l : Sym2 V) :=
  (C.slotSites S f r d l) ∩ (X.outerNeighbors S f).image X.single

include h hinj
theorem outerOrders_cost :
    X.totalOrders P (X.headOrders S f (X.outerNeighbors S f) h.feasible) ≤
      5 * ((X.enabledUnshared P S f r l).card + (X.regSlots S f r d l).card : ℝ) := by
  rw [X.headOrders_total h hinj P S f _ h.feasible (fun _ hz => X.outerNeighbor_site hz h.feasible)]
  let E := (X.outerNeighbors S f).filter fun z => 0 < P.p z
  have hp : (∑ z ∈ X.outerNeighbors S f, P.p z) ≤ (E.card : ℝ) := by
    rw [show (E.card : ℝ) = ∑ _ ∈ E, (1 : ℝ) by simp]
    unfold E
    rw [sum_filter]
    refine sum_le_sum fun z _ => ?_
    split
    · exact (P.p_bounds z).2
    rename_i hn
    exact le_of_not_gt hn
  have he : E.image X.single ⊆
      (X.enabledUnshared P S f r l).image X.single ∪ X.regSlots S f r d l := by
    intro T ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨hz,hp⟩ := mem_filter.mp hz
    obtain ⟨g,t,H⟩ := (mem_filter.mp hz).2
    by_cases hr : t = r ∨ t = l
    · refine mem_union_right _ (mem_inter.mpr ⟨H.slot_site h.feasible
        (mem_union_left _ (mem_filter.mpr ⟨C.mem_basicTriangles.mpr
          ⟨H.contact,g,C.single_nonbase h.feasible H.right H.second,t,H.outer,rfl⟩,?_⟩)),
          mem_image_of_mem _ hz⟩)
      rcases hr with rfl|rfl <;> simp
    push Not at hr
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr
      ⟨mem_univ _,hp,g,t,H.common h.feasible,H.outer,hr⟩))
  have hc := (card_le_card he).trans (card_union_le _ _)
  rw [card_image_of_injective _ X.single_inj,card_image_of_injective _ X.single_inj] at hc
  have hle := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_add] at hle
  linarith only [hle,hp,Nat.cast_nonneg (α := ℝ) E.card]

end RegularIndex
end
end Tuza.ColorPlan
