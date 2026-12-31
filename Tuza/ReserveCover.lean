import Tuza.DispPrice
import Tuza.MultiplePrepaid

/-! # A simultaneous fallback cover at the sites outside the retained set -/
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


def coverSingle (j : Fin (singleCount F)) : C.MarkBuy :=
  MarkBuy.pack (fun a : X.entry j => fun _ _ => longCross a.val)

def coverReserve : C.MarkBuy :=
  MarkBuy.pack (fun j : X.reserveSites => X.coverSingle j)

def reserveDuty (T : Edges V) : Prop :=
  ∃ j ∈ X.reserveSites, ∃ g r, C.Incidence (X.entry j) T g r

def reserveContract (a : Fin (singleCount F)) : Contract C :=
  fun i _ _ _ _ T => i = a ∧ X.reserveDuty T

theorem reserve_protects {σ : C.B → Fin 3} {b : Bool} {c : V → Bool}
    (hr : X.reserveDuty T) (hn : ¬ K.secured b σ c T) :
    ¬Disjoint T (X.coverReserve b σ c) := by
  obtain ⟨j,hj,g,r,I⟩ := hr
  have hm : g ∈ T := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := I; simp
  have hx : crossing g c := (I.unpaid hn).1
  refine not_disjoint_iff.mpr ⟨g,hm,?_⟩
  refine mem_biUnion.mpr ⟨⟨j,hj⟩,mem_univ _,?_⟩
  exact mem_biUnion.mpr ⟨⟨g,I.2.2.1⟩,mem_univ _,by simp [longCross,hx]⟩

include h

theorem cover_single_cost (j : Fin (singleCount F)) :
    markBill (C := C) (X.coverSingle j) ≤ 174 := by
  have ht := (h.feasible.valid _ (X.entry_single j)).subset (mem_singleton_self _)
  have hc := triangles_triple G _ ht
  refine (MarkBuy.pack_bound (C := C) (fun a : X.entry j => fun _ _ => longCross a.val)).trans ?_
  refine (sum_le_sum (g := fun _ => (58:ℚ)) fun a _ =>
    (longCross_bill C (triangle_subset_edges G ht a.property)).le).trans ?_
  norm_num [hc]

theorem cover_reserve_cost :
    markBill (C := C) X.coverReserve ≤ 174 * X.reserveSites.card := by
  refine (MarkBuy.pack_bound (C := C) (fun j : X.reserveSites => X.coverSingle j)).trans ?_
  simpa [mul_comm] using sum_le_sum (s := univ) (fun j _ => X.cover_single_cost h (j : X.reserveSites))

theorem reserve_ends (ha : j ∈ X.outsiders X.paidSitesAll) :
    X.ProtectedEnds X.paidSitesAll (X.reserveContract j) i := by
  intro f hf T ht hp hn w s c
  refine ⟨j,ha,rfl,?_⟩
  obtain ⟨hT,g,_,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨U,hU,hu,hm⟩ := hp
  have hg : g ∈ U := by
    obtain ⟨a,hat,hau⟩ := not_disjoint_iff.mp hm
    rw [mem_insert,mem_insert,mem_singleton] at hat
    rcases hat with rfl|rfl|rfl
    · have hd := h.feasible.disjoint hU (X.entry_single i) (fun h => hu (singleton_injective h))
      change Disjoint (support {U}) (support {X.entry i}) at hd
      rw [support_singleton,support_singleton] at hd
      exact False.elim (disjoint_left.mp hd hau hf)
    · exact hau
    exact False.elim (hr (mem_union_left _ (IsFeasible.single_sub hU hau)))
  have H : C.CommonContact (X.entry i) U f g r :=
    ⟨X.entry_single i,hU,hu.symm,hf,hg,.inl hr,hT⟩
  have I := H.at_first h.feasible (.inl ⟨hr,rfl⟩)
  rcases hn with ⟨m,hmi,hd,ht⟩|⟨m,_,hmi,ht,hd⟩
  · have hnr : m ∉ X.retainedSites := by
      intro hm
      have ho := X.claim_pending_sub.trans (X.page_pending_sub.trans X.pending_smaller)
      exact (mem_filter.mp (ho (X.retained_sub hm))).2 hd
    exact ⟨m,mem_sdiff.mpr ⟨mem_univ _,hnr⟩,X.hard_other h I hmi ht⟩
  exact ⟨m,mem_sdiff.mpr ⟨mem_univ _,fun hm => (mem_filter.mp hm).2 _ hd⟩,
    X.hard_other h I hmi ht⟩

end
end Tuza.ColorPlan.RegularIndex
