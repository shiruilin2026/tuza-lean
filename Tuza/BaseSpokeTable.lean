import Tuza.AdjacentRows

/-! # The four base–spoke exchanges of Lemma 4.1

The single is axy, the source is based on either xu or au and its
closing is cd. The target uses cd on one page and yv on the other.
Each replacement uses three singles and one book, scoring thirteen
against at most eleven. Both red edges have already been exposed.
-/

namespace Tuza.BaseSpokeTable
open Finset Sym2 Adjacent

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)} {g k : PageGroup (Sym2 V)}
  {r q : Sym2 V} {a x y u v c d : V}

private theorem trade (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (hg : g ∈ books F) (hk : k ∈ books F) (hr : r ∈ G.edgeSet) (hq : q ∈ G.edgeSet)
    (hr' : r ∉ occupied F) (hq' : q ∉ occupied F)
    (i j l m n o p s t b e w z : V)
    (hx : tri i j l ∪ tri m n o ∪ tri p s t ∪ tri b e w ∪ tri b e z ⊆
      insert r (insert q (S ∪ support g ∪ support k)))
    (hA : Disjoint (tri i j l) (tri m n o ∪ tri p s t ∪ tri b e w ∪ tri b e z))
    (hB : Disjoint (tri m n o) (tri p s t ∪ tri b e w ∪ tri b e z))
    (hC : Disjoint (tri p s t) (tri b e w ∪ tri b e z))
    (hb : w ≠ b) (he : w ≠ e) (hw : w ≠ z) : False := by
  have h3 := triangles_triple G
  have hgF := (mem_filter.mp hg).1
  have hkF := (mem_filter.mp hk).1
  have hU : ∀ f ∈ insert r (insert q (S ∪ support g ∪ support k)), f ∈ G.edgeSet := by
    intro f hf
    simp only [mem_insert,mem_union] at hf
    rcases hf with rfl|rfl|((hf|hf)|hf)
    · exact hr
    · exact hq
    · exact h.feasible.support_edge hs (by simpa using hf)
    · exact h.feasible.support_edge hgF hf
    · exact h.feasible.support_edge hkF hf
  have hset := hx
  simp only [union_subset_iff] at hset
  obtain ⟨⟨⟨⟨ha,hb'⟩,hc⟩,hm⟩,hn⟩ := hset
  obtain ⟨hne,hv⟩ := single_book (in_pool hU hm) (in_pool hU hn) h3 (page_meet hb he hw)
  have hbook : Fits (triangles G) (tri b e w ∪ tri b e z) 4 :=
    ⟨_,hv.feasible,by simp,(score_book hne).ge⟩
  have hfit : Fits (triangles G) (tri i j l ∪ tri m n o ∪ tri p s t ∪ tri b e w ∪ tri b e z) 13 := by
    simp only [union_assoc] at hA hB ⊢
    exact (one (in_pool hU ha)).add h3 ((one (in_pool hU hb')).add h3
      ((one (in_pool hU hc)).add h3 hbook hC) hB) hA
  let R : GroupFamily (Sym2 V) := {{S},g,k}
  have hR : R ⊆ F := insert_subset hs (insert_subset hgF (singleton_subset_iff.mpr hkF))
  have hc3 : R.card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  have hc2 : (books R).card ≤ 2 := by
    refine (card_le_card (show books R ⊆ {g,k} from ?_)).trans card_le_two
    intro h' hh'
    obtain ⟨hh',hc'⟩ := mem_filter.mp hh'
    exact (mem_insert.mp hh').resolve_left (fun heq => by simp [heq] at hc')
  have ho : occupied R = S ∪ support g ∪ support k := by simp [R,occupied,union_assoc]
  obtain ⟨P,hp,hocc,h13⟩ := hfit
  rw [← hocc,← ho] at hx
  have hle := (h.exchange h3 hR hp (Disjoint.mono_left hx
    (disjoint_insert_left.mpr ⟨fun ha => hr' (occupied_mono sdiff_subset ha),
      disjoint_insert_left.mpr ⟨fun ha => hq' (occupied_mono sdiff_subset ha),
        h.feasible.disjoint_parts hR⟩⟩))).1
  unfold score at hle h13
  omega

variable (h : IsOptimal (triangles G) F) (hs : {tri a x y} ∈ F)
    (hn : [a,x,y,u,v,c,d].Nodup)

include h hs hn in
/-- The singles axu, ayv, cdu and the book on xy with tips c and d. -/
theorem x_yc (hg : pairBook x u c d ∈ books F)
    (hk : pairBook y c v d ∈ books F)
    (ha : s(a,v) ∈ G.edgeSet) (hr : s(a,u) ∈ G.edgeSet)
    (ha' : s(a,v) ∉ occupied F) (hr' : s(a,u) ∉ occupied F) : False := by
  simp at hn
  refine trade h hs hg hk ha hr ha' hr' a x u a y v c d u x y c d ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [pairBook,tri_edges,insert_subset_iff]
  all_goals
    simp only [ne_eq,tri_edges,disjoint_union_right,disjoint_insert_left,disjoint_singleton_left,
      mem_insert,mem_singleton,Sym2.eq_iff]
    grind only

include h hs hn in
/-- The singles axu, ayv, cxy and the book on cd with tips u and v. -/
theorem x_vc (hg : pairBook x u c d ∈ books F)
    (hk : pairBook v c y d ∈ books F)
    (ha : s(a,v) ∈ G.edgeSet) (hr : s(a,u) ∈ G.edgeSet)
    (ha' : s(a,v) ∉ occupied F) (hr' : s(a,u) ∉ occupied F) : False := by
  simp at hn
  refine trade h hs hg hk ha hr ha' hr' a x u a y v c x y c d u v ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [pairBook,tri_edges,insert_subset_iff]
  all_goals
    simp only [ne_eq,tri_edges,disjoint_union_right,disjoint_insert_left,disjoint_singleton_left,
      mem_insert,mem_singleton,Sym2.eq_iff]
    grind only

include h hs hn in
/-- The singles axu, ady, cdu and the book on cv with tips a and y. -/
theorem a_yc (hg : pairBook a u c d ∈ books F)
    (hk : pairBook y c v d ∈ books F)
    (ha : s(a,v) ∈ G.edgeSet) (hr : s(x,u) ∈ G.edgeSet)
    (ha' : s(a,v) ∉ occupied F) (hr' : s(x,u) ∉ occupied F) : False := by
  simp at hn
  refine trade h hs hg hk ha hr ha' hr' a x u a d y c d u c v a y ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [pairBook,tri_edges,insert_subset_iff]
  all_goals
    simp only [ne_eq,tri_edges,disjoint_union_right,disjoint_insert_left,disjoint_singleton_left,
      mem_insert,mem_singleton,Sym2.eq_iff]
    grind only

include h hs hn in
/-- The singles adv, cdu, cvy and the book on ax with tips u and y. -/
theorem a_vc (hg : pairBook a u c d ∈ books F)
    (hk : pairBook v c y d ∈ books F)
    (ha : s(a,v) ∈ G.edgeSet) (hr : s(x,u) ∈ G.edgeSet)
    (ha' : s(a,v) ∉ occupied F) (hr' : s(x,u) ∉ occupied F) : False := by
  simp at hn
  refine trade h hs hg hk ha hr ha' hr' a d v c d u c v y a x u y ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [pairBook,tri_edges,insert_subset_iff]
  all_goals
    simp only [ne_eq,tri_edges,disjoint_union_right,disjoint_insert_left,disjoint_singleton_left,
      mem_insert,mem_singleton,Sym2.eq_iff]
    grind only

end Tuza.BaseSpokeTable
