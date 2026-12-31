import Tuza.Draft19Ends
import Tuza.Draft22Bases

/-! ## §18 assembly for every mixture of D′ endpoints (§19)

All other classes supply their ticket sites P. The only separation used
is disjointness of their sites from the D′ sites and the absence of a
second registration of a D′ use amongst those other classes. -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}
namespace Batch
variable {J : Type*} [Fintype J] (B : Batch C J) (h : IsOptimal (triangles G) F)
    {i j k : J}
variable {E : Finset (Edges V)} (P : ∀ i : E, C.TicketSite i.val)
    (hn : ∀ i j, ((P i).request j).role ≠ .prime)
    (ho : ∀ j, B.single j ∉ E)

abbrev Index := B.exposed ⊕ TicketSite.Slots P

structure Setup (B : Batch C J) (h : IsOptimal (triangles G) F)
    (P : ∀ i : E, C.TicketSite i.val) where
  A : C.TicketSheet (B.Index P)
  first : ∀ i, A.row (.inl i) = B.use h i
  other : ∀ i j, A.row (.inr ⟨i,j⟩) = (P i).request j
  nonprime : ∀ j, (A.row (.inr j)).role ≠ .prime
  separate : A.Separate

include h hn ho in
theorem setup : Nonempty (B.Setup h P) := by
  let Q := Sum.elim (B.use h) (TicketSite.row P)
  have cross (i : B.exposed) (j : TicketSite.Slots P) :
      (B.use h i).contact ≠ (TicketSite.row P j).contact := by
    intro he
    have hh := (B.use h i).owner h.feasible (B.row i.val).single (B.use_spec h i).2.1
      (P j.1).single ((P j.1).demand j.2) (he.symm ▸ (TicketSite.row P j).mem_demand)
    exact ho i.val (hh.symm ▸ j.1.property)
  have hu : Function.Injective (fun j => (Q j).contact) := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (B.use_unique h he)
    · exact (cross i j he).elim
    · exact (cross j i he.symm).elim
    exact congrArg Sum.inr (TicketSite.distinct P h.feasible he)
  obtain ⟨A,hA⟩ := TicketSheet.make h.feasible Q hu
  refine ⟨A,fun i => by rw [hA]; rfl,fun i j => by rw [hA]; rfl,
    fun j => by rw [hA]; exact hn j.1 j.2,?_⟩
  rw [TicketSheet.Separate,hA]
  rintro (i|i) (j|j) hi hj
  · simp [Q,(B.use_spec h i).2.2.1] at hi
  · simp [Q,(B.use_spec h i).2.2.1] at hi
  · simp [Q,(B.use_spec h j).2.2.1] at hj
  exact TicketSite.separate P h.feasible i j hi hj

local instance (priority := 3000) indexEq (B : Batch C J) (P : ∀ i : E, C.TicketSite i.val) : DecidableEq (B.Index P) :=
  fun a b => Classical.propDecidable (a = b)

namespace Setup
variable {B P h} (R : B.Setup h P)

def rows (T : B.pairs) : Finset (B.Index P) :=
  (univ.filter (fun i : B.exposed => B.request i.val = T.val)).image Sum.inl

theorem rows_iff (T : B.pairs) (j : B.Index P) :
    j ∈ rows (P := P) T ↔ ∃ i : B.exposed, j = Sum.inl i ∧ B.request i.val = T.val := by
  simp [rows,eq_comm,and_comm]

theorem geometry (T : B.pairs) :
    let L := B.ends h T
    rows (P := P) T = ∅ ∨
    (∃ j, rows (P := P) T = {j} ∧ (R.A.row j).PairedAt L.r L.u L.w L.v) ∨
    ∃ j k, j ≠ k ∧ rows (P := P) T = {j,k} ∧ (R.A.row j).PairedAt L.r L.u L.w L.v ∧
      (R.A.row k).PairedAt L.r L.w L.u L.z := by
  let L := B.ends h T
  by_cases hl : L.left ∈ B.exposed
  · let l : B.exposed := ⟨L.left,hl⟩
    have hL : (R.A.row (.inl l)).PairedAt L.r L.u L.w L.v := by
      rw [R.first]
      exact ((B.use_spec h l).2.2.2.2 T).1 rfl
    have hm : Sum.inl l ∈ rows (P := P) T := (rows_iff T _).mpr ⟨l,rfl,L.fst⟩
    by_cases hr : L.right ∈ B.exposed
    · let u : B.exposed := ⟨L.right,hr⟩
      refine .inr (.inr ⟨.inl l,.inl u,fun he => L.ne (congrArg Subtype.val (Sum.inl.inj he)),?_,hL,?_⟩)
      · refine Subset.antisymm ?_ (insert_subset hm (singleton_subset_iff.mpr
          ((rows_iff T _).mpr ⟨u,rfl,L.snd⟩)))
        intro j hj
        obtain ⟨i,rfl,hi⟩ := (rows_iff T _).mp hj
        rw [mem_insert,mem_singleton]
        exact (B.either_end h T hi).imp (fun he => congrArg Sum.inl (Subtype.ext he))
          (fun he => congrArg Sum.inl (Subtype.ext he))
      rw [R.first]
      exact ((B.use_spec h u).2.2.2.2 T).2 rfl
    refine .inr (.inl ⟨.inl l,Subset.antisymm ?_ (singleton_subset_iff.mpr hm),hL⟩)
    intro j hj
    obtain ⟨i,rfl,hi⟩ := (rows_iff T _).mp hj
    exact mem_singleton.mpr (congrArg Sum.inl (Subtype.ext
      ((B.either_end h T hi).resolve_right (fun he => hr (he ▸ i.property)))))
  left
  apply eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨i,rfl,hi⟩ := (rows_iff T _).mp hj
  rcases B.either_end h T hi with he|he
  · exact hl (he ▸ i.property)
  exact hl (L.order (he ▸ i.property))

def claim (T : B.pairs) : R.A.Claim :=
  let L := B.ends h T
  ⟨L.r,L.u,L.w,L.v,L.z,L.pair,rows (P := P) T,R.geometry T⟩

theorem request_eq (T : B.pairs) : (R.claim T).request = T.val := (B.ends h T).basic

def assembly : R.A.Assembly B.pairs where
  claim := R.claim
  disjoint := by
    intro T _ U _ hn
    refine disjoint_left.mpr fun j hj hk => ?_
    obtain ⟨i,rfl,hi⟩ := (rows_iff T _).mp hj
    obtain ⟨j,hj,hj'⟩ := (rows_iff U _).mp hk
    obtain rfl := Sum.inl.inj hj
    exact hn (Subtype.ext (hi.symm.trans hj'))
  full := by
    ext j
    rw [mem_biUnion]
    constructor
    · rintro ⟨T,_,ht⟩
      obtain ⟨i,rfl,hi⟩ := (rows_iff T _).mp ht
      rw [TicketSheet.pairedRows,TicketSheet.primes,mem_filter,mem_filter,R.first]
      have HH := B.use_spec h i
      exact ⟨⟨mem_univ _,HH.2.2.1⟩,HH.2.2.2.1.mpr (hi.symm ▸ T.property)⟩
    intro hj
    cases j with
    | inr j => exact (R.nonprime j (mem_filter.mp (mem_filter.mp hj).1).2).elim
    | inl i =>
      have hh := (mem_filter.mp hj).2
      rw [R.first] at hh
      let T : B.pairs := ⟨_,(B.use_spec h i).2.2.2.1.mp hh⟩
      exact ⟨T,mem_univ _,(rows_iff T _).mpr ⟨i,rfl,rfl⟩⟩

end Setup
end Batch
end
end Tuza.ColorPlan.Draft19
