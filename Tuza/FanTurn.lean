import Tuza.LatentTrade
import Tuza.SpecialTrade

/-! # A score-preserving local change at a two-spoke fan (§10.1) -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P Q : PageGroup (Sym2 V)} {S T : Finset (Sym2 V)}
    {a x y u v w z : V} {e f r g : Sym2 V}

/-- The two new groups use only the old supports and a single exterior red.
The old base disappears and all old nonbase edges remain nonbases. -/
structure FanTurn (G : SimpleGraph V) (S : Finset (Sym2 V)) (P : PageGroup (Sym2 V))
    (e r : Sym2 V) : Prop where
  old : e ∈ fixedEdges P
  size : P.card = 2
  realize : ∃ D, IsFeasible (triangles G) D ∧ score D = 7 ∧ D.card = 2 ∧
    occupied D ⊆ insert r (S ∪ support P) ∧ e ∉ occupied D ∧ bases D ⊆ {r}

structure Turned (G : SimpleGraph V) (H A : GroupFamily (Sym2 V))
    (S : Finset (Sym2 V)) (P : PageGroup (Sym2 V)) (e r : Sym2 V) : Prop where
  optimal : IsOptimal (triangles G) A
  support : occupied A ⊆ insert r (occupied H)
  bases_sub : bases A ⊆ insert r (bases H)
  keeps : ∀ i ∈ H, i ≠ P → i ≠ {S} → i ∈ A
  free : e ∉ occupied A
  off : ∀ d, d ∉ S → d ∉ Tuza.support P → d ≠ r → d ∉ core H → d ∉ core A

theorem FanTurn.apply (L : FanTurn G S P e r) (h : IsOptimal (triangles G) H)
    (hs : {S} ∈ H) (hp : P ∈ H) (hr : r ∉ occupied H) :
    ∃ A, Turned G H A S P e r := by
  obtain ⟨D,hD,h7,h2,hsub,ho,hb⟩ := L.realize
  let W : GroupFamily (Sym2 V) := {P,{S}}
  have hw : W ⊆ H := insert_subset hp (singleton_subset_iff.mpr hs)
  have hne : P ≠ {S} := by
    intro heq
    have := L.size
    simp [heq] at this
  have hw7 : score W = 7 := by
    have hh : books W = {P} := by
      ext i
      simp only [books,W,mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨rfl|rfl,hc⟩
        · rfl
        simp at hc
      rintro rfl
      exact ⟨.inl rfl,L.size⟩
    rw [score,hh,card_singleton,show W.card = 2 from card_pair hne]
  have hu : S ∪ support P ⊆ occupied W :=
    union_subset (IsFeasible.single_sub (by simp [W])) (support_subset_occupied (by simp [W]))
  have hd : Disjoint (occupied D) (occupied (H \ W)) := by
    refine disjoint_left.mpr fun x hx hm => ?_
    rcases mem_insert.mp (hsub hx) with rfl|hh
    · exact hr (occupied_mono sdiff_subset hm)
    exact disjoint_left.mp (h.feasible.disjoint_parts hw) (hu hh) hm
  refine ⟨_,h.exchange_optimal (triangles_triple G) hw hD hd (h7.trans hw7.symm)
    (h2.trans (card_pair hne).symm),?_,?_,?_,?_,?_⟩
  · rw [occupied_union]
    exact union_subset (hsub.trans (insert_subset_insert r (hu.trans (occupied_mono hw))))
      ((occupied_mono sdiff_subset).trans (subset_insert _ _))
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    rcases mem_union.mp hi with hi|hi
    · exact mem_insert.mpr (.inl (mem_singleton.mp (hb (mem_biUnion.mpr
        ⟨_,mem_filter.mpr ⟨hi,hc⟩,hx⟩))))
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hc⟩,hx⟩)
  · intro i hi hiP hiS
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,by simp [W,hiP,hiS]⟩)
  · rw [occupied_union,mem_union]
    exact not_or.mpr ⟨ho,disjoint_left.mp (h.feasible.disjoint_parts hw)
      (hu (mem_union_right _ (fixed_subset _ L.old)))⟩
  intro d hs' hp' hr' hc hm
  obtain ⟨i,hi,hdi⟩ := mem_biUnion.mp hm
  rcases mem_union.mp hi with hi|hi
  · have hdd := hsub (support_subset_occupied hi (fixed_subset _ hdi))
    simp [hr',hs',hp'] at hdd
  exact hc (mem_biUnion.mpr ⟨_,(mem_sdiff.mp hi).1,hdi⟩)

theorem FanTurn.of_triangles (hs : tri v x y ∈ triangles G)
    (hx : tri a u x ∈ triangles G) (hy : tri a u y ∈ triangles G)
    (hn : [a,u,v,x,y].Nodup) :
    FanTurn G (tri a x y) {tri u v x,tri u v y} s(u,v) s(a,u) := by
  simp at hn
  have eq : tri a u x ∩ tri a u y = {s(a,u)} := by
    ext e
    simp only [book_sides,mem_inter,mem_insert,mem_singleton]
    have h₁ : s(a,x) ≠ s(u,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
    have h₂ : s(u,x) ≠ s(a,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
    have h₃ : s(a,x) ≠ s(a,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
    have h₄ : s(u,x) ≠ s(u,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
    grind only
  obtain ⟨hne,hK⟩ := single_book hx hy (triangles_triple G) (by rw [eq,card_singleton])
  have hJ : ValidGroup (triangles G) {tri v x y} := .inl ⟨_,hs,rfl⟩
  have hd : Disjoint (occupied {{tri v x y}}) (occupied {{tri a u x,tri a u y}}) := by
    simp only [occupied_singleton,support_singleton,support_pair,book_sides,disjoint_insert_left,
      disjoint_singleton_left,mem_union,mem_insert,mem_singleton,Sym2.eq_iff]
    grind only
  have hdis := hJ.feasible.disjoint_of_occupied (triangles_triple G) hd
  refine ⟨by rw [fixed_pair]; simp [book_sides],card_pair ?_,
    _,hJ.feasible.union hK.feasible hd,?_,?_,?_,?_,?_⟩
  · intro heq
    have hm : s(u,x) ∈ tri u v y := by rw [← heq]; simp [book_sides]
    simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff] at hm
    grind only
  · rw [score_union hdis,score_single,score_book hne]
  · rw [card_union_of_disjoint hdis,card_singleton,card_singleton]
  · intro e he
    simp only [occupied_union,occupied_singleton,support_singleton,support_pair,book_sides,
      mem_union,mem_insert,mem_singleton] at he ⊢
    grind only
  · simp only [occupied_union,occupied_singleton,support_singleton,support_pair,book_sides,
      mem_union,mem_insert,mem_singleton,Sym2.eq_iff]
    grind only
  intro e he
  obtain ⟨i,hi,hei⟩ := mem_biUnion.mp he
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  simp only [mem_union,mem_singleton] at hi
  rcases hi with rfl|rfl
  · simp at hc
  rwa [fixed_pair,eq] at hei

end Tuza
