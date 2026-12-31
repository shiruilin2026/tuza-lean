import Tuza.AdjacentRows

/-! # The four exchanges for a released base and an ordinary choice

In Lemma 4.2 the released book and its target are removed together
with the single. The other spoke xd can be freed at the cost of at
most one point. The red edge is unoccupied, so it costs nothing.
-/

namespace Tuza.RigidTable
open Finset Sym2 Adjacent

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)} {g k : PageGroup (Sym2 V)}
  {r q : Sym2 V}

private theorem trade (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (hg : g ∈ books F) (hk : k ∈ books F) (hr : r ∈ G.edgeSet) (hq : q ∈ G.edgeSet)
    (hr' : r ∉ core F) (hq' : q ∉ occupied F)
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
  have hav : Avoidable (F \ R) {r,q} := by
    intro i hi
    have hiF := (mem_sdiff.mp hi).1
    have hv := h.feasible.valid i hiF
    have hpage : ∃ t ∈ i, r ∉ t := by
      by_contra! hall
      obtain ⟨t,ht⟩ := hv.nonempty
      exact hr' (mem_biUnion.mpr ⟨_,hiF,mem_fixed_iff.mpr
        ⟨subset_support ht (hall t ht),hall⟩⟩)
    obtain ⟨t,ht,hn⟩ := hpage
    exact ⟨_,ht,disjoint_insert_left.mpr ⟨hn,disjoint_singleton_left.mpr fun hq =>
      hq' (support_subset_occupied hiF (subset_support ht hq))⟩⟩
  have hsub : occupied P ⊆ occupied R ∪ {r,q} := by
    rw [union_comm,insert_union,singleton_union]
    exact hx
  have hle := h.request_cost h3 hR hp hsub hav
  have hc1 : ({r,q} ∩ occupied (F \ R)).card ≤ 1 := by
    refine (card_le_card (show {r,q} ∩ occupied (F \ R) ⊆ {r} from ?_)).trans
      (card_singleton _).le
    intro e he
    obtain ⟨he,hocc⟩ := mem_inter.mp he
    exact mem_singleton.mpr ((mem_insert.mp he).resolve_right fun hq =>
      hq' (mem_singleton.mp hq ▸ occupied_mono sdiff_subset hocc))
  unfold score at hle h13
  omega

variable {x y z d r p q : V}
    (h : IsOptimal (triangles G) F) (hs : {tri x y z} ∈ F)
    (hn : [x,y,z,d,r,p,q].Nodup)

include h hs hn in
/-- The singles dpy, dqx, rpq and the book on xz with tips r and y. -/
theorem x_pd (hg : pairBook x r p q ∈ books F)
    (hk : pairBook p d y q ∈ books F)
    (hxd : s(x,d) ∈ G.edgeSet) (hr : s(z,r) ∈ G.edgeSet)
    (hxd' : s(x,d) ∉ core F) (hr' : s(z,r) ∉ occupied F) : False := by
  simp at hn
  refine trade h hs hg hk hxd hr hxd' hr' d p y d q x r p q x z r y ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [pairBook,tri_edges,insert_subset_iff]
  all_goals
    simp only [ne_eq,tri_edges,disjoint_union_right,disjoint_insert_left,disjoint_singleton_left,
      mem_insert,mem_singleton,Sym2.eq_iff]
    grind only

include h hs hn in
/-- The singles dxy, rxz, pyz and the book on pq with tips d and r. -/
theorem z_pd (hg : pairBook z r p q ∈ books F)
    (hk : pairBook p d y q ∈ books F)
    (hxd : s(x,d) ∈ G.edgeSet) (hr : s(x,r) ∈ G.edgeSet)
    (hxd' : s(x,d) ∉ core F) (hr' : s(x,r) ∉ occupied F) : False := by
  simp at hn
  refine trade h hs hg hk hxd hr hxd' hr' d x y r x z p y z p q d r ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [pairBook,tri_edges,insert_subset_iff]
  all_goals
    simp only [ne_eq,tri_edges,disjoint_union_right,disjoint_insert_left,disjoint_singleton_left,
      mem_insert,mem_singleton,Sym2.eq_iff]
    grind only

include h hs hn in
/-- The singles rpq, rxz, qxy and the book on dp with tips x and y. -/
theorem x_py (hg : pairBook x r p q ∈ books F)
    (hk : pairBook p y d q ∈ books F)
    (hxd : s(x,d) ∈ G.edgeSet) (hr : s(z,r) ∈ G.edgeSet)
    (hxd' : s(x,d) ∉ core F) (hr' : s(z,r) ∉ occupied F) : False := by
  simp at hn
  refine trade h hs hg hk hxd hr hxd' hr' r p q r x z q x y d p x y ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [pairBook,tri_edges,insert_subset_iff]
  all_goals
    simp only [ne_eq,tri_edges,disjoint_union_right,disjoint_insert_left,disjoint_singleton_left,
      mem_insert,mem_singleton,Sym2.eq_iff]
    grind only

include h hs hn in
/-- The singles dxy, rpq, rxz and the book on yz with tips p and q. -/
theorem z_py (hg : pairBook z r p q ∈ books F)
    (hk : pairBook p y d q ∈ books F)
    (hxd : s(x,d) ∈ G.edgeSet) (hr : s(x,r) ∈ G.edgeSet)
    (hxd' : s(x,d) ∉ core F) (hr' : s(x,r) ∉ occupied F) : False := by
  simp at hn
  refine trade h hs hg hk hxd hr hxd' hr' d x y r p q r x z y z p q ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [pairBook,tri_edges,insert_subset_iff]
  all_goals
    simp only [ne_eq,tri_edges,disjoint_union_right,disjoint_insert_left,disjoint_singleton_left,
      mem_insert,mem_singleton,Sym2.eq_iff]
    grind only

end Tuza.RigidTable
