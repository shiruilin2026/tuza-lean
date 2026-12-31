import Tuza.DistinctBranches
import Tuza.SharedTrade

/-! # Three new singles at two dispensable incidences (Lemma 3.2)

All cost computations here are independent of the orientation of the
blocks. We isolate precisely the three red edges used by this exchange.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {s₀ i : S} {t₀ j : T}
    {p : S → Finset (Sym2 V)} {q : T → Finset (Sym2 V)}
    {κ f r d : S → Sym2 V} {ℓ g a e : T → Sym2 V}
    (A : C.Branch S s₀ p κ f r d) (Y : C.Branch T t₀ q ℓ g a e)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hw : p s₀ = q t₀) (hne : S ≠ T) (hi : i ≠ s₀) (hj : j ≠ t₀)

structure TradeData (G : SimpleGraph V) (O : GroupFamily (Sym2 V))
    (d e w r z : Sym2 V) (b c : PageGroup (Sym2 V))
    (D : GroupFamily (Sym2 V)) (P : Finset (Finset (Sym2 V))) : Prop where
  left : b ∈ books O
  right : c ∈ books O
  diff : b ≠ c
  close_left : d ∈ closings G b
  close_right : e ∈ closings G c
  ne : d ≠ e
  sub : D ⊆ O
  out_left : b ∉ D
  out_right : c ∉ D
  pack : IsPacking (triangles G) P
  gain : score D + 3 ≤ 3 * P.card
  miss_left : d ∉ P.biUnion id
  miss_right : e ∉ P.biUnion id
  uses : ∀ x ∈ P.biUnion id, x ∈ occupied D ∨ x ∈ fixedEdges b ∨ x ∈ fixedEdges c ∨
    x = w ∨ x = r ∨ x = z

include A Y h hw hne hi hj in
theorem Branch.choice_trade (hd : Disjoint (p i) (q j)) (hde : d i ≠ e j) :
    ∃ b c D P, TradeData G (F \ C.B) (d i) (e j) (r s₀) (r i) (a j) b c D P := by
  let D : GroupFamily (Sym2 V) := {{S},{T}}
  let P := ({p i,q j,p s₀} : Finset _)
  have hs := C.single_ordinary A.single
  have ht := C.single_ordinary Y.single
  have hst : Disjoint S T := by
    simpa using (show Disjoint (support {S}) (support {T}) from
      h.feasible.disjoint A.single Y.single (by simpa using hne))
  have hf : (t₀ : Sym2 V) = f s₀ := by
    have hm := (Y.trans.2 t₀).demand_mem
    rw [← hw,A.eq,mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with he|he|he
    · exact False.elim (disjoint_left.mp hst s₀.property (he ▸ t₀.property))
    · exact he
    · exact False.elim (C.red_out h.feasible (A.red s₀)
        (IsFeasible.single_sub ht (he ▸ t₀.property)))
  have hp := A.trans.separated h A.single hi
  have hq : Disjoint (q j) (p s₀) := by rw [hw]; exact Y.trans.separated h Y.single hj
  have ha := A.calls i hi
  have hb := Y.calls j hj
  have hdi := C.calls_free h.feasible ha
  have hej := C.calls_free h.feasible hb
  obtain ⟨b,hb',hfb,hdb⟩ := ha
  obtain ⟨c,hc',hgc,hec⟩ := hb
  have hb := C.ordinary hb'
  have hc := C.ordinary hc'
  have hbc : b ≠ c := by
    rintro rfl
    obtain ⟨hb,hcard⟩ := mem_filter.mp hb
    exact hde (card_le_one.mp
      ((h.feasible.valid b (mem_sdiff.mp hb).1).closings_card hcard) _ hdb _ hec)
  have hsD : {S} ∈ D := by simp [D]
  have htD : {T} ∈ D := by simp [D]
  have hsub : D ⊆ F \ C.B := insert_subset hs (singleton_subset_iff.mpr ht)
  have hn {b} (hx : b ∈ books (F \ C.B)) : b ∉ D := by
    have hh := (mem_filter.mp hx).2
    simp only [D,mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> simp at hh
  have hpack : IsPacking (triangles G) P := by
    have h₀ := (empty_packing (triangles G)).insert (A.trans.2 s₀).1 (by simp)
    have h₁ := h₀.insert (Y.trans.2 j).1 (by simpa using hq)
    exact h₁.insert (A.trans.2 i).1 (by simpa using And.intro hd hp)
  have hcard : P.card = 3 := by
    have hpq : p i ≠ q j := fun hh => disjoint_left.mp hd (A.trans.2 i).demand_mem
      (hh ▸ (A.trans.2 i).demand_mem)
    have hpw : p i ≠ p s₀ := fun hh => disjoint_left.mp hp (A.trans.2 i).demand_mem
      (hh ▸ (A.trans.2 i).demand_mem)
    have hqw : q j ≠ p s₀ := fun hh => disjoint_left.mp hq (Y.trans.2 j).demand_mem
      (hh ▸ (Y.trans.2 j).demand_mem)
    rw [show P = insert (p i) {q j,p s₀} from rfl,card_insert_of_notMem
      (by simp [hpq,hpw]),card_pair hqw]
  have hgain : score D + 3 ≤ 3 * P.card := by
    rw [hcard,show D = {{S}} ∪ {{T}} by simp [D],
      score_union (by simp [hne]),score_single,score_single]
  have huses : ∀ x ∈ P.biUnion id, x ∈ occupied D ∨ x ∈ fixedEdges b ∨ x ∈ fixedEdges c ∨
      x = r s₀ ∨ x = r i ∨ x = a j := by
    intro x hx
    obtain ⟨t,ht',hx⟩ := mem_biUnion.mp hx
    change x ∈ t at hx
    simp only [P,mem_insert,mem_singleton] at ht'
    have hs' := IsFeasible.single_sub hsD
    have ht'₀ := IsFeasible.single_sub htD
    rcases ht' with rfl|rfl|rfl
    · rw [A.eq,mem_insert,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact .inl (hs' i.property)
      · exact .inr (.inl hfb)
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
    · rw [Y.eq,mem_insert,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact .inl (ht'₀ j.property)
      · exact .inr (.inr (.inl hgc))
      · exact .inr (.inr (.inr (.inr (.inr rfl))))
    · rw [A.eq,← hf,mem_insert,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact .inl (hs' s₀.property)
      · exact .inl (ht'₀ t₀.property)
      · exact .inr (.inr (.inr (.inl rfl)))
  have hmiss {x} (hx : x ∉ core (F \ C.B)) (hxx : x ∈ extended G (F \ C.B)) :
      x ∉ P.biUnion id := by
    intro hx'
    have hred (y) (hy : C.Red y) (he : x = y) := C.red_external h.feasible hy (he ▸ hxx)
    rcases huses _ hx' with hm|hm|hm|hm|hm|hm
    · obtain ⟨u,hu,hxu⟩ := mem_biUnion.mp hm
      refine hx (mem_biUnion.mpr ⟨u,hsub hu,?_⟩)
      simp only [D,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl <;> simpa using hxu
    · exact hx (mem_biUnion.mpr ⟨b,(mem_filter.mp hb).1,hm⟩)
    · exact hx (mem_biUnion.mpr ⟨c,(mem_filter.mp hc).1,hm⟩)
    · exact hred _ (A.red s₀) hm
    · exact hred _ (A.red i) hm
    · exact hred _ (Y.red j) hm
  exact ⟨b,c,D,P,hb,hc,hbc,hdb,hec,hde,hsub,hn hb,hn hc,hpack,hgain,
    hmiss hdi (mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b,hb,hdb⟩,hdi⟩)),
    hmiss hej (mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨c,hc,hec⟩,hej⟩)),huses⟩

end Tuza.ColorPlan
