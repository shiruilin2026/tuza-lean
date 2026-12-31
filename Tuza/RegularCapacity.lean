import Tuza.RegularNeighbors

/-! # Surviving spoke capacities at a regular single

A neighboring choice must use one of the two local spokes or a spoke
on a page opposite one of them. Remove any edges already in the
supplement before applying the dual capacity bound.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R U : Finset (Sym2 V)} {a b r e f m n : Sym2 V}

def conflictSet (C : ColorPlan G F) (e : Sym2 V) : Finset (Sym2 V) :=
  insert e (univ.filter fun f => f ∉ core (F \ C.B) ∧ Tuza.Opposed (F \ C.B) e f)

theorem mem_conflictSet : f ∈ C.conflictSet e ↔
    f = e ∨ (f ∉ core (F \ C.B) ∧ Tuza.Opposed (F \ C.B) e f) := by
  simp [conflictSet]

theorem OrdinarySpoke.conflict_card (A : C.OrdinarySpoke e) (h : IsFeasible (triangles G) F) :
    (C.conflictSet e).card ≤ 3 := by
  obtain ⟨i,hi,he,hn⟩ := A
  obtain ⟨hi,hic⟩ := mem_filter.mp hi
  have hO : IsFeasible (triangles G) (F \ C.B) := h.mono sdiff_subset
  obtain ⟨u,hu,hd⟩ := hO.avoid_noncore hn _ hi
  have hne := disjoint_singleton_left.mp hd
  have hs : C.conflictSet e ⊆ insert e (u \ fixedEdges i) := by
    intro f hf
    rcases mem_conflictSet.mp hf with hfe|⟨hfn,j,hj,hej,_,hall⟩
    · exact mem_insert.mpr (.inl hfe)
    obtain rfl := hO.owner hi hj he hej
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨(hall u hu).resolve_left hne,
      fun hfi => hfn (mem_biUnion.mpr ⟨i,hi,hfi⟩)⟩)
  have hv := hO.valid _ hi
  have hn := hv.fixed_card (triangles_triple G)
  rw [ite_eq_left hic] at hn
  have hc := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_sdiff_of_subset (show fixedEdges i ⊆ u from
    fun _ he => (mem_fixed_iff.mp he).2 _ hu),triangles_triple G _ (hv.subset hu)] at hc
  omega

/-- Incompatible regular choices must intersect in a spoke or use
opposite pages of the same ordinary book. -/
theorem CommonContact.conflict (A : C.CommonContact S T a b r)
    (h : IsOptimal (triangles G) F) (L : C.Regular S m R) (M : C.Regular T n U) :
    ∃ e ∈ R.erase m, ∃ f ∈ U.erase n, f ∈ C.conflictSet e := by
  by_cases hd : Disjoint (R.erase m) (U.erase n)
  · by_contra! hn
    refine A.incompatible h L M ((C.compatible_iff h.feasible L M).mpr ⟨hd,?_⟩)
    intro i hi e he f hf hei hfi
    obtain ⟨hi,hic⟩ := mem_filter.mp hi
    obtain ⟨_,_,_,hfn⟩ := M.spoke hf
    by_contra hpage
    apply hn _ he _ hf
    refine mem_conflictSet.mpr (.inr ⟨hfn,i,hi,hei,hfi,?_⟩)
    obtain ⟨p,q,_,rfl⟩ := card_eq_two.mp hic
    rw [support_pair,mem_union] at hei hfi
    intro u hu
    have h₁ : ¬(e ∈ p ∧ f ∈ p) := fun hh => hpage ⟨p,by simp,hh⟩
    have h₂ : ¬(e ∈ q ∧ f ∈ q) := fun hh => hpage ⟨q,by simp,hh⟩
    rw [mem_insert,mem_singleton] at hu
    grind only
  obtain ⟨e,he,hf⟩ := not_disjoint_iff.mp hd
  exact ⟨_,he,_,hf,mem_conflictSet.mpr (.inl rfl)⟩

namespace RegularIndex
open Tuza.Credits.RegularPlan
variable (X : C.RegularIndex) {s : X.sites}

def pool (r : X.rows) := C.conflictSet (X.left r) ∪ C.conflictSet (X.right r)
def capacities (r : X.rows) := X.pool r \ supplement G F

theorem pool_card (r : X.rows) (h : IsFeasible (triangles G) F) : (X.pool r).card ≤ 6 := by
  have h₁ := (X.spokes r).1.conflict_card h
  have h₂ := (X.spokes r).2.conflict_card h
  exact (card_union_le _ _).trans (by omega)

theorem mem_pool {r : X.rows} : f ∈ X.pool r ↔
    ∃ e ∈ (X.choice r).erase (X.edge (X.owner r)), f ∈ C.conflictSet e := by
  rw [X.pair]
  simp [pool]

theorem local_sub (r : X.rows) :
    (X.choice r).erase (X.edge (X.owner r)) ⊆ X.capacities r := by
  intro f hf
  exact mem_sdiff.mpr ⟨X.mem_pool.mpr ⟨f,hf,mem_conflictSet.mpr (.inl rfl)⟩,
    disjoint_left.mp (X.survives r) (mem_erase.mp hf).2⟩

theorem neighbor_hit (r : X.rows) (h : IsOptimal (triangles G) F)
    (q : X.rows) (hq : X.owner q ∈ X.neighbors (X.owner r)) :
    X.left q ∈ X.capacities r ∨ X.right q ∈ X.capacities r := by
  obtain ⟨_,_,_,A⟩ := X.mem_neighbors.mp hq
  obtain ⟨e,he,f,hf,hc⟩ := A.conflict h (X.regular r) (X.regular q)
  have hm : f ∈ X.capacities r := mem_sdiff.mpr ⟨X.mem_pool.mpr ⟨e,he,hc⟩,
    disjoint_left.mp (X.survives q) (mem_erase.mp hf).2⟩
  rw [X.pair,mem_insert,mem_singleton] at hf
  rcases hf with rfl|rfl
  · exact .inl hm
  exact .inr hm

theorem six_spokes (h : IsOptimal (triangles G) F) (r : X.rows) :
    SpokeEstimate X.owner X.left X.right (X.owner r) (X.neighbors (X.owner r)) 12 := by
  refine .cover (X.capacities r) ?_ (X.neighbor_hit r h)
  have hc : (X.capacities r).card ≤ 6 := (card_le_card sdiff_subset).trans (X.pool_card r h.feasible)
  exact_mod_cast (show 2 * (X.capacities r).card ≤ 12 by omega)

theorem reserve_spokes (h : IsOptimal (triangles G) F) (r : X.rows) {k : ℚ}
    (hk : 2 * ((X.capacities r).card : ℚ) - 2 ≤ k)
    (he : ∀ q, X.owner q = X.owner r →
      (X.choice q).erase (X.edge (X.owner q)) ⊆ X.capacities r) :
    SpokeEstimate X.owner X.left X.right (X.owner r) (X.neighbors (X.owner r)) k := by
  refine .reserve (X.capacities r) hk (X.neighbor_hit r h) ?_
  intro q hq
  have hh := he q hq
  rw [X.pair] at hh
  exact ⟨hh (by simp),hh (by simp)⟩

theorem unique_choice_bound (h : IsOptimal (triangles G) F) (r : X.rows)
    (he : ∀ q, X.owner q = X.owner r → X.choice q = X.choice r) :
    SpokeEstimate X.owner X.left X.right (X.owner r) (X.neighbors (X.owner r)) 10 := by
  refine X.reserve_spokes h r ?_ ?_
  · have hn : (X.capacities r).card ≤ 6 :=
      (card_le_card sdiff_subset).trans (X.pool_card r h.feasible)
    have hq : ((X.capacities r).card : ℚ) ≤ 6 := by exact_mod_cast hn
    linarith
  intro q hq
  rw [he q hq,hq]
  exact X.local_sub r

theorem degree_twelve (h : IsOptimal (triangles G) F) (P : X.Plans) (hp : 0 < P.p s) :
    (∑ t ∈ X.neighbors s, P.p t) ≤ (12 : ℝ) + 2 * (1 - P.p s) := by
  obtain ⟨r,rfl,_⟩ := P.enabled_choice hp
  simpa using P.degree_estimate _ _ (X.irreflexive _) (X.six_spokes h r)

end RegularIndex
end
end Tuza.ColorPlan
