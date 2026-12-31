import Tuza.PriorityAdjacency
import Tuza.StrongLengths

/-! # From actual contact counts to the priority option hypotheses -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l m n : Sym2 V}
    (h : IsOptimal (triangles G) F) (hs : {S} ∈ F) (he : e ∈ S)

noncomputable def exteriorOptions (C : ColorPlan G F) (e : Sym2 V) : Finset (Sym2 V) := by
  classical
  exact univ.filter (C.ExteriorOption e)

@[simp] theorem mem_exteriorOptions : r ∈ C.exteriorOptions e ↔ C.ExteriorOption e r := by
  simp [exteriorOptions]

theorem mem_exteriorBases : T ∈ C.exteriorBases e ↔
    T ∈ C.baseTriangles e ∧ ∃ r ∈ T, r ∉ extended G F := by
  classical
  exact mem_filter

theorem ExteriorOption.triangle (A : C.ExteriorOption e r) :
    ∃ a d, C.Calls a d ∧ {e,a,r} ∈ triangles G := by
  obtain ⟨hr,a,d,t,hc,htag,_,ht⟩ := A
  obtain rfl := C.exterior_tag htag hr
  exact ⟨a,d,hc,ht⟩

include hs he in
theorem card_exteriorOptions : (C.exteriorOptions e).card = (C.exteriorBases e).card := by
  have hex (k) (hk : k ∈ C.exteriorOptions e) :
      ∃ a d, C.Calls a d ∧ {e,a,k} ∈ triangles G :=
    (mem_exteriorOptions.mp hk).triangle
  choose a d hc ht using hex
  refine card_bij (fun k hk => {e,a k hk,k}) ?_ ?_ ?_
  · intro k hk
    have ho := (mem_exteriorOptions.mp hk).1
    exact mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr
      ⟨ht k hk,_,_,_,hc k hk,.inl ho,rfl⟩,k,by simp,ho⟩
  · intro k hk l hl heq
    have hm : k ∈ ({e,a l hl,l} : Finset _) := by rw [← heq]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    have ho := (mem_exteriorOptions.mp hk).1
    have hn := mem_union_left (supplement G F) (IsFeasible.single_sub hs he)
    have hn' := mem_union_left (supplement G F)
      (in_old_support (core_subset _ (hc l hl).base_core))
    exact (hm.resolve_left (ne_of_mem_of_not_mem hn ho).symm).resolve_left
      (ne_of_mem_of_not_mem hn' ho).symm
  · intro T hT
    obtain ⟨hT,r,hr,hout⟩ := mem_exteriorBases.mp hT
    obtain ⟨hT,b,m,s,hb,_,rfl⟩ := C.mem_baseTriangles.mp hT
    have hn := mem_union_left (supplement G F) (IsFeasible.single_sub hs he)
    have hn' := mem_union_left (supplement G F) (in_old_support (core_subset _ hb.base_core))
    rw [mem_insert,mem_insert,mem_singleton] at hr
    obtain rfl := (hr.resolve_left (ne_of_mem_of_not_mem hn hout).symm).resolve_left
      (ne_of_mem_of_not_mem hn' hout).symm
    have hopt : r ∈ C.exteriorOptions e := mem_exteriorOptions.mpr
      ⟨hout,b,m,r,hb,.inl ⟨hout,rfl⟩,.inl hout,hT⟩
    exact ⟨r,hopt,contact_of_same_red (ht r hopt) hT rfl rfl⟩

theorem NoBasicOff.of_empty (hS : S = {f,e,m}) (ha : C.basicTriangles e = ∅)
    (hb : C.basicTriangles m = ∅) : C.NoBasicOff S f := by
  intro g hg hgf k hk
  obtain ⟨hout,a,ha',ht⟩ := hk
  have hm := C.mem_basicTriangles.mpr ⟨ht,a,ha',k,hout,rfl⟩
  rw [hS,mem_insert,mem_insert,mem_singleton] at hg
  rcases hg.resolve_left hgf with rfl|rfl
  · rw [ha] at hm; exact notMem_empty _ hm
  · rw [hb] at hm; exact notMem_empty _ hm

include hs he in
theorem PriorityBC.of_count (X : C.NoBasicOff S f) (hne : e ≠ f)
    (hc : 2 ≤ (C.exteriorBases e).card) : C.PriorityBC S f := by
  rw [← card_exteriorOptions hs he] at hc
  obtain ⟨r,s,hr,hs,hne'⟩ := one_lt_card_iff.mp hc
  exact ⟨X,e,he,hne,r,s,mem_exteriorOptions.mp hr,mem_exteriorOptions.mp hs,hne'⟩

include h hs he in
theorem PriorityL.of_counts (X : C.NoBasicOff S f) (hne : e ≠ f)
    (hc : (C.exteriorBases e).card = 1) (ht : 3 ≤ (C.baseTriangles e).card) :
    ∃ r, C.PriorityL S f e r := by
  rw [← card_exteriorOptions hs he] at hc
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (C.exteriorOptions e).card by omega)
  exact ⟨r,X,he,hne,(C.three_base_iff h hs he).mpr ht,mem_exteriorOptions.mp hr,
    fun _ hk => card_le_one.mp hc.le _ (mem_exteriorOptions.mpr hk) _ hr⟩

theorem PriorityP.of_contacts (X : C.NoBasicOff S f) (he : e ∈ S) (hm : m ∈ S)
    (hef : e ≠ f) (hmf : m ≠ f) (hem : e ≠ m)
    (ht : {e,a,r} ∈ triangles G) (hu : {m,b,r} ∈ triangles G)
    (ha : C.Calls a d) (hb : C.Calls b l) (hr : r ∉ extended G F) : C.PriorityP S f :=
  ⟨X,e,he,m,hm,hef,hmf,hem,r,⟨hr,a,d,r,ha,.inl ⟨hr,rfl⟩,.inl hr,ht⟩,
    ⟨hr,b,l,r,hb,.inl ⟨hr,rfl⟩,.inl hr,hu⟩⟩

end Tuza.ColorPlan
