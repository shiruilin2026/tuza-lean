import Tuza.TargetExchange

/-! # The two positions of a base contact relative to a target block -/

namespace Tuza.TargetExchange
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {g i : PageGroup (Sym2 V)}
  {a b c t x y z w : V} {k : Sym2 V}

private theorem complete (h : ValidGroup (triangles G) i) (hc : i.card = 2)
    (hk : k ∈ closings G i) (hx : OnGroup i x) (hy : OnGroup i y) (hne : x ≠ y) :
    s(x, y) ∈ insert k (support i) := by
  obtain ⟨a,b,c,d,rfl,_,_⟩ := h.shape hc
  obtain rfl := mem_singleton.mp (closing_subset G a b c d hk)
  rw [on_pair] at hx hy
  rw [mem_insert,Sym2.eq_iff,support_pair,mem_union]
  have h₁ := @edge_of_endpoints V _ a b c x y
  have h₂ := @edge_of_endpoints V _ a b d x y
  grind only

private theorem fourth (h : ValidGroup (triangles G) i) (hc : i.card = 2)
    (hk : k ∈ closings G i) (hd : s(x, z) ∈ insert k (support i))
    (hy : OnGroup i y) (hyx : y ≠ x) (hyz : y ≠ z) :
    ∃ w, w ≠ x ∧ w ≠ z ∧ w ≠ y ∧
      s(y, x) ∈ insert k (support i) ∧ s(y, z) ∈ insert k (support i) ∧
      s(x, w) ∈ insert k (support i) ∧ s(z, w) ∈ insert k (support i) ∧
      s(y, w) ∈ insert k (support i) := by
  have hx := block_endpoint hk hd (by simp : x ∈ s(x, z))
  have hz := block_endpoint hk hd (by simp : z ∈ s(x, z))
  obtain ⟨K,hK,hall⟩ := h.completed hc hk
  have hl : ({x,z,y} : Finset V).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  obtain ⟨w,hw,hwn⟩ := not_subset.mp (show ¬ K ⊆ {x,z,y} from fun hs => by
    have := card_le_card hs
    omega)
  have hm : 1 < K.card := by omega
  obtain ⟨u,hu,hwu⟩ := exists_mem_ne hm w
  have hw' := block_endpoint hk (hall w hw u hu hwu.symm) (by simp : w ∈ s(w, u))
  simp only [mem_insert,mem_singleton,not_or] at hwn
  obtain ⟨hwx,hwz,hwy⟩ := hwn
  exact ⟨w,hwx,hwz,hwy,complete h hc hk hy hx hyx,complete h hc hk hy hz hyz,
    complete h hc hk hx hw' (Ne.symm hwx),complete h hc hk hz hw' (Ne.symm hwz),
    complete h hc hk hy hw' (Ne.symm hwy)⟩

omit [Fintype V] in
private theorem apart {d e f : V}
    (hn : let hit := fun x => x = d ∨ x = e ∨ x = f
          ¬(hit a ∧ hit b) ∧ ¬(hit b ∧ hit c) ∧ ¬(hit c ∧ hit a)) :
    Disjoint (tri a b c) (tri d e f) := by
  refine disjoint_left.mpr fun r hr hr' => ?_
  simp only [tri,mem_insert,mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact hn.1 ⟨endpoint_of_tri hr' (by simp),endpoint_of_tri hr' (by simp)⟩
  · exact hn.2.1 ⟨endpoint_of_tri hr' (by simp),endpoint_of_tri hr' (by simp)⟩
  · exact hn.2.2 ⟨endpoint_of_tri hr' (by simp),endpoint_of_tri hr' (by simp)⟩

private theorem safe_triangle {X : Finset (Sym2 V)} (hx : ∀ e ∈ X, e ∈ G.edgeSet)
    (hab : s(a, b) ∈ X) (hbc : s(b, c) ∈ X) (hac : s(a, c) ∈ X) :
    tri a b c ∈ triangles G ∧ tri a b c ⊆ X := by
  refine ⟨triangle_mem G (hx _ hab) (hx _ hbc) (show G.Adj a c from hx _ hac).symm,?_⟩
  rw [tri_edges]
  exact insert_subset hab (insert_subset hbc (singleton_subset_iff.mpr hac))

/-- Write the single as abc and its contact as abt. If the target meets
the single at c, take abt, acx, txz, czw. If it meets the single at b,
keep abc and take atx, btz, xzw. The last triangle is one face of the
replacement book, which already suffices for a strict improvement. -/
theorem impossible (h : IsOptimal (triangles G) F)
    (hs : {tri a b c} ∈ F) (hg : {tri a t x,tri a t z} ∈ F)
    (hi : i ∈ F) (hic : i.card = 2) (hk : k ∈ closings G i) (hko : k ∉ occupied F)
    (hd : s(x, z) ∈ insert k (support i)) (ht : tri a b t ∈ triangles G)
    (hr : s(b, t) ∉ occupied F) (hxz : x ≠ z)
    (hdis : Disjoint (support {tri a t x,tri a t z}) (insert k (support i)))
    (hv : OnGroup i b ∨ OnGroup i c) : False := by
  let g := ({tri a t x,tri a t z} : PageGroup (Sym2 V))
  let S := tri a b c
  let R : GroupFamily (Sym2 V) := {{S},g,i}
  let X := insert s(b, t) (insert k (occupied R))
  have hgF : g ∈ F := hg
  have hsF : {S} ∈ F := hs
  have hvS := (h.feasible.valid _ hs).subset (mem_singleton_self _)
  have hvg := h.feasible.valid _ hg
  have hvi := h.feasible.valid _ hi
  have hsub : R ⊆ F :=
    insert_subset hsF (insert_subset hgF (singleton_subset_iff.mpr hi))
  have hfree : Disjoint X (occupied (F \ R)) := by
    refine disjoint_insert_left.mpr ⟨fun hm => hr (in_old_support hm),
      disjoint_insert_left.mpr ⟨fun hm => hko (in_old_support hm),h.feasible.disjoint_parts hsub⟩⟩
  have hsafe : ∀ e ∈ X, e ∈ G.edgeSet := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact triangle_subset_edges G ht (by simp [tri])
    rcases mem_insert.mp he with rfl | he
    · exact (mem_closings.mp hk).1
    obtain ⟨j,hj,hej⟩ := mem_biUnion.mp he
    obtain ⟨v,hv',hev⟩ := mem_biUnion.mp hej
    exact triangle_subset_edges G ((h.feasible.valid _ (hsub hj)).subset hv') hev
  have keep (j) (hj : j ∈ R) : support j ⊆ X :=
    fun _ he => mem_insert_of_mem (mem_insert_of_mem (support_subset_occupied hj he))
  have oldS : tri a b c ⊆ X := by simpa [S] using keep {S} (mem_insert_self _ _)
  have oldG : support {tri a t x,tri a t z} ⊆ X := keep g (by simp [R])
  have oldI : insert k (support i) ⊆ X :=
    insert_subset (mem_insert_of_mem (mem_insert_self _ _)) (keep i (by simp [R]))
  have eab := oldS (by simp [tri] : s(a, b) ∈ _)
  have ebc := oldS (by simp [tri] : s(b, c) ∈ _)
  have eac := oldS (tip_edge _ _ _)
  have eat := oldG (by simp [tri] : s(a, t) ∈ _)
  have etx := oldG (by simp [tri] : s(t, x) ∈ _)
  have etz := oldG (by simp [tri] : s(t, z) ∈ _)
  have eax := oldG (by simp [tri_edges] : s(a, x) ∈ _)
  have exz := oldI hd
  have ebt : s(b, t) ∈ X := mem_insert_self _ _
  obtain ⟨hab,hbc,hca⟩ := tri_distinct hvS
  obtain ⟨_,hbt,hta⟩ := tri_distinct ht
  obtain ⟨_,htx,hxa⟩ := tri_distinct (hvg.subset (by simp : tri a t x ∈ _))
  obtain ⟨_,htz,hza⟩ := tri_distinct (hvg.subset (by simp : tri a t z ∈ _))
  have hsg : Disjoint (tri a b c) (support {tri a t x,tri a t z}) := by
    rw [← support_singleton (tri a b c)]
    refine h.feasible.disjoint hs hg ?_
    intro heq
    have hgc : g.card = 2 := by
      apply card_pair
      intro hh
      have := endpoint_of_tri (show s(t, x) ∈ tri a t z by rw [← hh]; simp [tri])
        (by simp : x ∈ s(t, x))
      grind only
    change {S} = g at heq
    simp [← heq] at hgc
  have avoid {u v : V} (hu : s(a, u) ∈ tri a b c)
      (hv : s(a, v) ∈ support {tri a t x,tri a t z}) : u ≠ v :=
    fun heq => disjoint_left.mp hsg hu (heq ▸ hv)
  have hbx : b ≠ x := avoid (by simp [tri]) (by simp [tri_edges])
  have hbz : b ≠ z := avoid (by simp [tri]) (by simp [tri_edges])
  have hcx : c ≠ x := avoid (by simp [tri_edges]) (by simp [tri_edges])
  have hcz : c ≠ z := avoid (by simp [tri_edges]) (by simp [tri_edges])
  have hct : c ≠ t := avoid (by simp [tri_edges]) (by simp [tri])
  have hw (w) (he : s(x, w) ∈ insert k (support i)) : w ≠ a ∧ w ≠ t := by
    have hnot := disjoint_right.mp hdis he
    constructor
    · rintro rfl
      exact hnot (by simp [tri])
    · rintro rfl
      exact hnot (by rw [Sym2.eq_swap]; simp [tri])
  rcases hv with hv | hv
  · obtain ⟨w,hwx,hwz,hwb,_,hbzi,hxw,hzw,_⟩ := fourth hvi hic hk hd hv hbx hbz
    obtain ⟨hwa,hwt⟩ := hw w hxw
    refine four h (triangles_triple G) hs hg hi hfree ⟨hvS,oldS⟩
      (safe_triangle hsafe eat etx eax) (safe_triangle hsafe ebt etz (oldI hbzi))
      (safe_triangle hsafe exz (oldI hzw) (oldI hxw)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals apply apart; dsimp; grind only
  · obtain ⟨w,hwx,hwz,hwc,hcxi,hczi,hxw,hzw,hcw⟩ := fourth hvi hic hk hd hv hcx hcz
    obtain ⟨hwa,hwt⟩ := hw w hxw
    refine four h (triangles_triple G) hs hg hi hfree (safe_triangle hsafe eab ebt eat)
      (safe_triangle hsafe eac (oldI hcxi) eax) (safe_triangle hsafe etx exz etz)
      (safe_triangle hsafe (oldI hczi) (oldI hzw) (oldI hcw)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals apply apart; dsimp; grind only

end Tuza.TargetExchange
