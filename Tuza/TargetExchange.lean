import Tuza.Released
import Tuza.Partners

/-!
# The local exchange for a target block (§3.1)

First reorient a block on the red edge, if needed, keeping the target
intact. The four new triangles will then use only the two books, the
single, the red edge and the extra edge of the target.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {g i : PageGroup (Sym2 V)}
  {T S : Finset (Sym2 V)} {e f r d k : Sym2 V}

theorem ColorPlan.free_red_keep_target (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (hi : i ∈ C.B) (hr : C.Red r) (hri : r ∉ insert (C.extra i) (support i))
    (ht : T ∈ triangles G) (hrt : r ∈ T) (het : e ∈ T) (he : e ∈ occupied (F \ C.B)) :
    ∃ F', IsOptimal (triangles G) F' ∧ F \ C.B ⊆ F' ∧ i ∈ F' ∧
      C.extra i ∉ occupied F' ∧ r ∉ occupied F' := by
  have hiF := (mem_filter.mp (C.sub hi)).1
  by_cases hro : r ∈ occupied F
  case neg => exact ⟨F,h,sdiff_subset,hiF,(C.closes _ hi).2,hro⟩
  obtain ⟨j,hj,hrj⟩ := mem_biUnion.mp hro
  have hjB : j ∈ C.B := by
    by_contra hn
    exact C.red_out h.feasible hr (support_subset_occupied (mem_sdiff.mpr ⟨hj,hn⟩) hrj)
  have hij : i ≠ j := by
    rintro rfl
    exact hri (mem_insert_of_mem hrj)
  obtain ⟨l,hl,hel⟩ := mem_biUnion.mp he
  have hen := disjoint_left.mp (C.rest_disjoint h.feasible hl hjB) hel
  have hjc := (mem_filter.mp (C.sub hjB)).2
  obtain ⟨a,ha,hac,has,havoid⟩ := (h.feasible.valid _ hj).orient_away hjc
    (C.closes _ hjB).1 ht het hen
  have hjsub : ({j} : GroupFamily (Sym2 V)) ⊆ F := singleton_subset_iff.mpr hj
  have hd : Disjoint (occupied {a}) (occupied (F \ {j})) := by
    rw [occupied_singleton]
    refine Disjoint.mono_left has (disjoint_insert_left.mpr ⟨?_,h.feasible.disjoint_rest hj⟩)
    exact fun hm => (C.closes _ hjB).2 (in_old_support hm)
  have hsc : score {a} = score {j} := by simp [score_unit,hac,hjc]
  have hopt := h.exchange_optimal (triangles_triple G) hjsub ha.feasible hd hsc (by simp)
  refine ⟨_,hopt,?_,mem_union_right _ (mem_sdiff.mpr ⟨hiF,by simpa using hij⟩),?_,?_⟩
  · intro p hp
    obtain ⟨hpf,hpn⟩ := mem_sdiff.mp hp
    exact mem_union_right _ (mem_sdiff.mpr ⟨hpf,fun h' => hpn ((mem_singleton.mp h') ▸ hjB)⟩)
  · rw [occupied_union,occupied_singleton,mem_union,not_or]
    have hdis := h.feasible.blocks_disjoint C.sub C.closes C.injective hi hjB hij
    exact ⟨fun hm => disjoint_left.mp hdis (mem_insert_self _ _) (has hm),
      fun hm => (C.closes _ hi).2 (in_old_support hm)⟩
  · rw [occupied_union,occupied_singleton,mem_union,not_or]
    exact ⟨disjoint_right.mp havoid hrt,disjoint_left.mp (h.feasible.disjoint_rest hj) hrj⟩

namespace TargetExchange

variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)} {L : GroupFamily E}
  {A B D W X : Finset E} {P : Finset (Finset E)}

private theorem enlarge (h3 : TripleSystem H) (hp : IsPacking H P) (ha : A ∈ H)
    (hd : ∀ v ∈ P, Disjoint A v) :
    IsPacking H (insert A P) ∧ (insert A P).card = P.card + 1 := by
  refine ⟨hp.insert ha hd,card_insert_of_notMem fun hm => ?_⟩
  obtain ⟨e,he⟩ := h3.ne ha
  exact disjoint_left.mp (hd _ hm) he he

/-- Four disjoint triangles inside the resources of a single and two
books would improve the score from at most eleven to twelve. -/
theorem four (h : IsOptimal H L) (h3 : TripleSystem H)
    {p q : PageGroup E} {s : Finset E} (hs : {s} ∈ L) (hp : p ∈ L) (hq : q ∈ L)
    (hd : Disjoint X (occupied (L \ {{s},p,q})))
    (ha : A ∈ H ∧ A ⊆ X) (hb : B ∈ H ∧ B ⊆ X) (hc : D ∈ H ∧ D ⊆ X)
    (hw : W ∈ H ∧ W ⊆ X)
    (hab : Disjoint A B) (hac : Disjoint A D) (haw : Disjoint A W)
    (hbc : Disjoint B D) (hbw : Disjoint B W) (hcw : Disjoint D W) : False := by
  have h1 : IsPacking H {W} := by simp [IsPacking,hw.1]
  obtain ⟨h2,he2⟩ := enlarge h3 h1 hc.1 (by simpa using hcw)
  obtain ⟨h3',he3⟩ := enlarge h3 h2 hb.1 (by simpa using And.intro hbc hbw)
  obtain ⟨h4,he4⟩ := enlarge h3 h3' ha.1 (by simpa using And.intro hab (And.intro hac haw))
  have hsub : ({{s},p,q} : GroupFamily E) ⊆ L :=
    insert_subset hs (insert_subset hp (singleton_subset_iff.mpr hq))
  have hfree : occupied (allSingles {A,B,D,W}) ⊆ X := by
    rw [occupied_allSingles]
    intro a hmem
    obtain ⟨v,hv,hav⟩ := mem_biUnion.mp hmem
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ha.2 hav
    · exact hb.2 hav
    · exact hc.2 hav
    · exact hw.2 hav
  have hle := (h.exchange h3 hsub h4.feasible (hd.mono_left hfree)).1
  have hcl : (books {{s},p,q}).card ≤ 2 := by
    refine (card_le_card (show books {{s},p,q} ⊆ {p,q} from ?_)).trans card_le_two
    intro a hh
    obtain ⟨ha,hac⟩ := mem_filter.mp hh
    exact (mem_insert.mp ha).resolve_left (fun he => by simp [he] at hac)
  have hcount : ({{s},p,q} : GroupFamily E).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  rw [score_allSingles,he4,he3,he2,card_singleton,score] at hle
  omega

end TargetExchange
end Tuza
