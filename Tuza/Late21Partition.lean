import Tuza.Late21Register

/-! # Splitting the remaining G and Z sites by actual paired red

A short-to-short contact cannot survive among the ungrouped sites.
The paid subfamily consists of whole fibres and therefore retains
the common activation tests and the price from the original family. -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open Tuza.Requests (act buy mem_buy Gpayment Gsecond twoRed)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g r t k l p q : Sym2 V}
    {a x y u v w z : V} {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace LatePair
variable {E : Finset (Edges V)} (L R : Edges V → Sym2 V)

include h in
theorem short_red (A : C.LatePair S e r) (J : C.PriorityJoin S T f g k)
    (hf : f ≠ e) : k = r := by
  cases A with
  | fan Z => exact Z.short_red h J hf
  | grows A =>
    have hb : C.BasicKey f k :=
      ⟨J.outer,g,C.single_nonbase h.feasible J.right J.second,J.contact⟩
    rcases ClassZ.sides J.first hf with rfl|rfl
    · exact A.one.first.iff.mp hb
    exact A.one.second.iff.mp hb

def repeatedSet (E : Finset (Edges V)) :=
  E.filter fun S => 2 ≤ (Requests.groupAt E R (R S)).card

omit [Fintype V] in
theorem whole_group (hr : r ∈ (repeatedSet R E).image R) :
    Requests.groupAt (repeatedSet R E) R r = Requests.groupAt E R r ∧
    2 ≤ (Requests.groupAt E R r).card := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hr
  have H := (mem_filter.mp hS).2
  refine ⟨?_,H⟩
  ext T
  constructor
  · intro ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,he⟩
  intro ht
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,by rw [he]; exact H⟩,he⟩

omit [Fintype V] in
theorem repeated_iff (hs : S ∈ E) :
    S ∈ repeatedSet R E ↔ ∃ T ∈ E, S ≠ T ∧ R T = R S := by
  constructor
  · intro hm
    have hc := (mem_filter.mp hm).2
    obtain ⟨A,hA,B,hB,hn⟩ := one_lt_card.mp hc
    by_cases he : S = A
    · exact ⟨B,(mem_filter.mp hB).1,he.symm ▸ hn,(mem_filter.mp hB).2⟩
    exact ⟨A,(mem_filter.mp hA).1,he,(mem_filter.mp hA).2⟩
  rintro ⟨T,hT,hn,he⟩
  exact mem_filter.mpr ⟨hs,one_lt_card.mpr ⟨S,mem_filter.mpr ⟨hs,rfl⟩,
    T,mem_filter.mpr ⟨hT,he⟩,hn⟩⟩

variable (H : ∀ S ∈ E, C.LatePair S (L S) (R S))
include h H

theorem short_target (hs : S ∈ E \ repeatedSet R E)
    (J : C.PriorityJoin S T f g k) (hf : f ≠ L S) (ht : T ∈ E) : g = L T := by
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
  by_contra hg
  exact hn ((repeated_iff R hs).mpr ⟨T,ht,(J.common h.feasible).ne,
    ((H T ht).short_red h J.flip hg).symm.trans ((H S hs).short_red h J hf)⟩)

include hi in
theorem pay_repeated : Account C (repeatedSet R E) := by
  apply grouped_account (E := repeatedSet R E) h hi L R (fun S hs => H S (mem_filter.mp hs).1)
  intro r hr
  rw [(whole_group R hr).1]
  exact (whole_group R hr).2

include hi in
theorem split :
    ∃ (D U : Finset (Edges V)), E = D ∪ U ∧ Disjoint D U ∧
      Account C D ∧ Set.InjOn R ↑U ∧
      ∀ S ∈ U, ∀ T ∈ E, ∀ f g k, C.PriorityJoin S T f g k → f ≠ L S → g = L T := by
  refine ⟨repeatedSet R E,E \ repeatedSet R E,?_,disjoint_left.mpr (fun _ hs ht => (mem_sdiff.mp ht).2 hs),
    pay_repeated h hi L R H,?_,fun _ hs _ ht _ _ _ J hf => short_target h L R H hs J hf ht⟩
  · exact (union_sdiff_of_subset (filter_subset _ _)).symm
  intro S hs T ht he
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
  exact by_contra fun hne => hn ((repeated_iff R hs).mpr
    ⟨T,(mem_sdiff.mp ht).1,hne,he.symm⟩)

end LatePair
end
end Tuza.ColorPlan
