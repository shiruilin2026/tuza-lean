import Tuza.ListSizes
import Tuza.ExteriorKeys

/-!
# Contact triangles and class counts for the short lists

At a demand of a single, the basic list and the full base list can each
be counted by distinct triangles or by distinct classes. These equalities
are separate because general loose contacts need not have distinct keys.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} (C : ColorPlan G F) {S T U : Finset (Sym2 V)}
  {e f g d a r s k l : Sym2 V}

noncomputable def basicKeys (e : Sym2 V) : Finset (Sym2 V) := by
  classical
  exact univ.filter (C.BasicKey e)

noncomputable def baseKeys (e : Sym2 V) : Finset (Sym2 V) := by
  classical
  exact univ.filter (C.BaseKey e)

/-- The basic witnesses through the demand, counted as graph triangles. -/
noncomputable def basicTriangles (e : Sym2 V) : Finset (Finset (Sym2 V)) := by
  classical
  exact (triangles G).filter fun T =>
    ∃ f ∈ occupied (F \ C.B) \ bases (F \ C.B), ∃ r ∉ extended G F, T = {e,f,r}

/-- The full contacts through the demand with partner on a released base. -/
noncomputable def baseTriangles (e : Sym2 V) : Finset (Finset (Sym2 V)) := by
  classical
  exact (triangles G).filter fun T => ∃ f d r, C.Calls f d ∧ C.Red r ∧ T = {e,f,r}

@[simp] theorem mem_basicKeys : k ∈ C.basicKeys e ↔ C.BasicKey e k := by
  simp [basicKeys]

@[simp] theorem mem_baseKeys : k ∈ C.baseKeys e ↔ C.BaseKey e k := by
  simp [baseKeys]

theorem mem_basicTriangles : T ∈ C.basicTriangles e ↔ T ∈ triangles G ∧
    ∃ f ∈ occupied (F \ C.B) \ bases (F \ C.B), ∃ r ∉ extended G F, T = {e,f,r} :=
  by classical exact mem_filter

theorem mem_baseTriangles : T ∈ C.baseTriangles e ↔ T ∈ triangles G ∧
    ∃ f d r, C.Calls f d ∧ C.Red r ∧ T = {e,f,r} :=
  by classical exact mem_filter

/-- A full contact either has an ordinary nonbase partner or uses a
released base. The latter always has an input by the plan axiom. -/
theorem incidence_key (hi : C.Incidence S T e k) : C.PlainKey e k ∨ C.BaseKey e k := by
  obtain ⟨ht,_,_,_,f,hf,r,hr,htag,rfl⟩ := hi
  by_cases hb : f ∈ bases (F \ C.B)
  · obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hb
    have hrel := C.released_base hi hf hfi
    obtain ⟨d,hd,_⟩ := C.input _ hrel
    exact .inr ⟨f,d,r,⟨i,hrel,hfi,hd⟩,htag,hr,ht⟩
  · exact .inl ⟨f,mem_sdiff.mpr ⟨(mem_sdiff.mp hf).1,hb⟩,r,htag,hr,ht⟩

theorem incidence_any (hi : C.Incidence S T e k) : C.AnyKey e k :=
  (C.incidence_key hi).imp_left PlainKey.loose

theorem Incidence.any {C : ColorPlan G F} (hi : C.Incidence S T e k) : C.AnyKey e k :=
  C.incidence_any hi

variable (h : IsOptimal (triangles G) F) (hs : {S} ∈ F) (he : e ∈ S)

include h hs he in
/-- Two presentations of full base contacts have equal class precisely
when they describe the same triangle. -/
theorem base_triangle_iff (ht : T ∈ triangles G) (hu : U ∈ triangles G)
    (hT : T = {e,f,r}) (hU : U = {e,g,s}) (hf : C.Calls f d) (hg : C.Calls g a)
    (hr : C.Red r) (hz : C.Red s) (hk : C.Tag r k) (hl : C.Tag s l) :
    k = l ↔ T = U := by
  constructor
  · exact fun hkl => by_contra fun hn =>
      C.same_edge_class h hs he ht hu hn hT hU hf hg hr hz hk hl hkl
  · intro heq
    have hm : r ∈ U := by rw [← heq,hT]; simp
    rw [hU,mem_insert,mem_insert,mem_singleton] at hm
    have hn := C.red_out h.feasible hr
    have hed := IsFeasible.single_sub (C.single_ordinary hs) he
    obtain ⟨i,hi,hgi,_⟩ := hg
    have hgd := support_subset_occupied (mem_filter.mp (C.ordinary hi)).1 (fixed_subset _ hgi)
    have hrs := (hm.resolve_left (ne_of_mem_of_not_mem hed hn).symm).resolve_left
      (ne_of_mem_of_not_mem hgd hn).symm
    exact C.tag_unique h.feasible hk (hrs.symm ▸ hl)

include hs he in
theorem card_basicKeys : (C.basicKeys e).card = (C.basicTriangles e).card := by
  have hex (k) (hk : k ∈ C.basicKeys e) :
      ∃ f ∈ occupied (F \ C.B) \ bases (F \ C.B), {e,f,k} ∈ triangles G :=
    (C.mem_basicKeys.mp hk).2
  choose f hf ht using hex
  refine card_bij (fun k hk => {e,f k hk,k}) ?_ ?_ ?_
  · intro k hk
    exact C.mem_basicTriangles.mpr ⟨ht k hk,_,hf k hk,k,(C.mem_basicKeys.mp hk).1,rfl⟩
  · intro k hk l hl heq
    exact (C.basic_triangle_iff hs he (ht k hk) (ht l hl) rfl rfl
      (mem_sdiff.mp (hf l hl)).1 (C.mem_basicKeys.mp hk).1).mpr heq
  · intro T hT
    obtain ⟨hu,g,hg,r,hr,rfl⟩ := C.mem_basicTriangles.mp hT
    have hk := C.mem_basicKeys.mpr (show C.BasicKey e r from ⟨hr,g,hg,hu⟩)
    exact ⟨r,hk,contact_of_same_red (ht r hk) hu rfl rfl⟩

include h hs he in
theorem card_baseKeys : (C.baseKeys e).card = (C.baseTriangles e).card := by
  have hex (k) (hk : k ∈ C.baseKeys e) :
      ∃ f d r, C.Calls f d ∧ C.Tag r k ∧ C.Red r ∧ {e,f,r} ∈ triangles G :=
    C.mem_baseKeys.mp hk
  choose f d r hf hk hr ht using hex
  refine card_bij (fun k h => {e,f k h,r k h}) ?_ ?_ ?_
  · intro k h'
    exact C.mem_baseTriangles.mpr ⟨ht k h',_,_,_,hf k h',hr k h',rfl⟩
  · intro k h₁ l h₂ heq
    exact (C.base_triangle_iff h hs he (ht k h₁) (ht l h₂) rfl rfl (hf k h₁) (hf l h₂)
      (hr k h₁) (hr l h₂) (hk k h₁) (hk l h₂)).mpr heq
  · intro T hT
    obtain ⟨hu,g,a,s,hg,hz,rfl⟩ := C.mem_baseTriangles.mp hT
    obtain ⟨k,htag⟩ := C.tag_of_red hz
    have h' := C.mem_baseKeys.mpr (show C.BaseKey e k from ⟨g,a,s,hg,htag,hz,hu⟩)
    exact ⟨k,h',(C.base_triangle_iff h hs he (ht k h') hu rfl rfl (hf k h') hg (hr k h') hz
      (hk k h') htag).mp rfl⟩

include hs he in
theorem two_basic_iff : Two (C.BasicKey e) ↔ 2 ≤ (C.basicTriangles e).card := by
  rw [← C.card_basicKeys hs he]
  change Two (C.BasicKey e) ↔ 1 < (C.basicKeys e).card
  simp only [Two,one_lt_card_iff,mem_basicKeys]

include hs he in
theorem three_basic_iff : Three (C.BasicKey e) ↔ 3 ≤ (C.basicTriangles e).card := by
  rw [← C.card_basicKeys hs he]
  change Three (C.BasicKey e) ↔ 2 < (C.basicKeys e).card
  simp only [Three,two_lt_card_iff,mem_basicKeys]

include h hs he in
theorem two_base_iff : Two (C.BaseKey e) ↔ 2 ≤ (C.baseTriangles e).card := by
  rw [← C.card_baseKeys h hs he]
  change Two (C.BaseKey e) ↔ 1 < (C.baseKeys e).card
  simp only [Two,one_lt_card_iff,mem_baseKeys]

include hs he in
theorem two_basic (hc : 2 ≤ (C.basicTriangles e).card) : Two (C.BasicKey e) :=
  (C.two_basic_iff hs he).mpr hc

include hs he in
theorem three_basic (hc : 3 ≤ (C.basicTriangles e).card) : Three (C.BasicKey e) :=
  (C.three_basic_iff hs he).mpr hc

include h hs he in
theorem two_base (hc : 2 ≤ (C.baseTriangles e).card) : Two (C.BaseKey e) :=
  (C.two_base_iff h hs he).mpr hc

end Tuza.ColorPlan
