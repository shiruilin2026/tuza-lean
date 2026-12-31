import Tuza.MeetsExchange

/-! # Two sources at one target

When two bases in a contact have a common target, their shared endpoint
forces disjoint input edges. A matching between those two edges inside
the target completes an exchange of three books for five singles.
-/

namespace Tuza
open Finset Sym2

variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)}
  {L R : GroupFamily E} {t p q m n : Finset E} {r : E}

/-- A packing of five singles cannot be supported on three groups and an
unoccupied edge. -/
theorem IsOptimal.no_five (h : IsOptimal H L) (h3 : TripleSystem H)
    (hs : R ⊆ L) (hc : R.card ≤ 3) (hr : r ∉ occupied L)
    (ht : t ∈ H) (hp : p ∈ H) (hq : q ∈ H) (hm : m ∈ H) (hn : n ∈ H)
    (hd : Disjoint t (p ∪ q ∪ m ∪ n)) (hdp : Disjoint p (q ∪ m ∪ n))
    (hdq : Disjoint q (m ∪ n)) (hdm : Disjoint m n)
    (hu : t ∪ p ∪ q ∪ m ∪ n ⊆ insert r (occupied R)) : False := by
  have hdn : IsPacking H {n} := by simp [IsPacking,hn]
  have h2 := hdn.insert hm (by simpa using hdm)
  simp only [disjoint_union_right] at hd hdq hdp
  have h3' := h2.insert hq (by simp [hdq])
  have h4 := h3'.insert hp (by simp [hdp])
  have h5 := h4.insert ht (by simp [hd])
  have hmem {x y} (hx : x ∈ H) (hd : Disjoint x y) : x ≠ y := by
    rintro rfl
    obtain ⟨a,ha⟩ := h3.ne hx
    exact disjoint_left.mp hd ha ha
  have hc5 : ({t,p,q,m,n} : Finset (Finset E)).card = 5 := by
    simp [card_insert_of_notMem,hmem ht hd.1.1.1,hmem ht hd.1.1.2,hmem ht hd.1.2,
      hmem ht hd.2,hmem hp hdp.1.1,hmem hp hdp.1.2,hmem hp hdp.2,hmem hq hdq.1,
      hmem hq hdq.2,hmem hm hdm]
  have hdR : r ∉ occupied (L \ R) := fun he => hr (occupied_mono sdiff_subset he)
  have hk : Avoidable (L \ R) {r} := by
    intro j hj
    obtain ⟨u,hu⟩ := (h.feasible.valid j (mem_sdiff.mp hj).1).nonempty
    exact ⟨_,hu,disjoint_singleton_left.mpr fun he =>
      hdR (support_subset_occupied hj (subset_support hu he))⟩
  have ho : occupied (allSingles {t,p,q,m,n}) ⊆ occupied R ∪ {r} := by
    rw [occupied_allSingles,biUnion_insert,biUnion_insert,biUnion_insert,biUnion_insert,
      singleton_biUnion,union_comm (occupied R),singleton_union]
    simpa only [id_eq,union_assoc] using hu
  have hcost := h.request_cost h3 hs h5.feasible ho hk
  have hR : (books R).card ≤ R.card := card_filter_le _ _
  have hx : ({r} ∩ occupied (L \ R)).card ≤ 1 :=
    (card_le_card inter_subset_left).trans (card_singleton _).le
  rw [score_allSingles,hc5,score] at hcost
  omega

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {g i k : PageGroup (Sym2 V)}
  {u v w a b x y : V} {d : Sym2 V}

/-- Label the source of a request by its base and closing. -/
theorem ValidGroup.source_at (h : ValidGroup (triangles G) g) (hg : g.card = 2)
    (he : s(u,v) ∈ fixedEdges g) (hd : s(a,b) ∈ closings G g) :
    g = {tri u v a,tri u v b} := by
  obtain ⟨c,z,p,q,rfl,_,hint⟩ := h.shape hg
  have hd' := mem_singleton.mp (closing_subset G c z p q hd)
  rw [fixed_pair,hint,mem_singleton,Sym2.eq_iff] at he
  rw [Sym2.eq_iff] at hd'
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hd' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact pair_comm _ _
  · rw [tri_swap v u a,tri_swap v u b]
  · rw [tri_swap v u a,tri_swap v u b,pair_comm]

/-- A book has at most one missing pair among its four vertices, even
when that pair is absent from the graph. -/
theorem ValidGroup.missing_pair (h : ValidGroup (triangles G) k) (hk : k.card = 2)
    (hu : OnGroup k u) (hv : OnGroup k v) (hw : OnGroup k w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    s(u,v) ∈ support k ∨ s(u,w) ∈ support k := by
  obtain ⟨a,b,c,z,rfl,_,_⟩ := h.shape hk
  rw [on_pair] at hu hv hw
  rw [support_pair,mem_union,mem_union]
  have huvc := @edge_of_endpoints V _ a b c u v
  have huvz := @edge_of_endpoints V _ a b z u v
  have huwc := @edge_of_endpoints V _ a b c u w
  have huwz := @edge_of_endpoints V _ a b z u w
  grind only

/-- A book meeting the released base at one endpoint cannot be its target. -/
theorem ValidGroup.no_joint_request (h : ValidGroup (triangles G) g) (hg : g.card = 2)
    (he : s(u,v) ∈ fixedEdges g) (hd : d ∈ closings G g)
    (hi : ValidGroup (triangles G) i) (hic : i.card = 2)
    (hui : OnGroup i u) (hdis : Disjoint (support g) (support i)) :
    d ∉ support i := by
  induction d using Sym2.ind with | h a b =>
  obtain rfl := h.source_at hg he hd
  obtain ⟨_,_,hau⟩ := tri_distinct (h.subset (by simp : tri u v a ∈ _))
  obtain ⟨_,_,hbu⟩ := tri_distinct (h.subset (by simp : tri u v b ∈ _))
  have hab := (show G.Adj a b from (mem_closings.mp hd).1).ne
  intro hdi
  have ha : OnGroup i a := ⟨_,hdi,by simp⟩
  have hb : OnGroup i b := ⟨_,hdi,by simp⟩
  rcases hi.missing_pair hic hui ha hb hau.symm hbu.symm hab with h'|h'
  · exact disjoint_right.mp hdis h' (by simp [tri_edges])
  · exact disjoint_right.mp hdis h' (by simp [tri_edges])

private theorem cross_pair (h : ValidGroup (triangles G) k) (hk : k.card = 2)
    (ha : s(a,b) ∈ support k) (hx : s(x,y) ∈ support k)
    (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y) :
    (s(a,x) ∈ support k ∧ s(b,y) ∈ support k) ∨
    (s(a,y) ∈ support k ∧ s(b,x) ∈ support k) := by
  have ha' : OnGroup k a := ⟨_,ha,by simp⟩
  have hb' : OnGroup k b := ⟨_,ha,by simp⟩
  have hx' : OnGroup k x := ⟨_,hx,by simp⟩
  have hy' : OnGroup k y := ⟨_,hx,by simp⟩
  have h1 := h.missing_pair hk ha' hx' hy' hax hay hxy
  have h2 := h.missing_pair hk hb' hx' hy' hbx hby hxy
  have h3 := h.missing_pair hk hx' ha' hb' hax.symm hbx.symm hab
  have h4 := h.missing_pair hk hy' ha' hb' hay.symm hby.symm hab
  rw [Sym2.eq_swap (a := x) (b := a),Sym2.eq_swap (a := x) (b := b)] at h3
  rw [Sym2.eq_swap (a := y) (b := a),Sym2.eq_swap (a := y) (b := b)] at h4
  tauto

theorem IsFeasible.support_edge (h : IsFeasible (triangles G) F)
    (hg : g ∈ F) (hd : d ∈ support g) : d ∈ G.edgeSet := by
  obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hd
  exact triangle_subset_edges G ((h.valid g hg).subset ht) hm

omit [Fintype V] in
private theorem four_neq (h : Disjoint (support {tri u v a,tri u v b})
    (support {tri u w x,tri u w y})) :
    a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ v ≠ x ∧ v ≠ y ∧ a ≠ w ∧ b ≠ w := by
  have hne {z l} (hz : s(u,z) ∈ support {tri u v a,tri u v b})
      (hl : s(u,l) ∈ support {tri u w x,tri u w y}) : z ≠ l := by
    rintro rfl
    exact disjoint_left.mp h hz hl
  repeat' constructor
  all_goals apply hne <;> simp [tri_edges]

/-- The five triangles have edges in the two sources, the target and the
red edge. Exactly two of the target's remaining edges are needed. -/
private theorem five (h : IsOptimal (triangles G) F)
    (ht : tri u v w ∈ triangles G) (hr : s(v,w) ∉ occupied F)
    (hg : {tri u v a,tri u v b} ∈ F) (hi : {tri u w x,tri u w y} ∈ F)
    (hd : Disjoint (support {tri u v a,tri u v b}) (support {tri u w x,tri u w y}))
    (hk : k ∈ F) (hab : s(a,b) ∈ support k) (hxy : s(x,y) ∈ support k)
    (hax : s(a,x) ∈ support k) (hby : s(b,y) ∈ support k) : False := by
  let g := ({tri u v a,tri u v b} : PageGroup (Sym2 V))
  let i := ({tri u w x,tri u w y} : PageGroup (Sym2 V))
  let R : GroupFamily (Sym2 V) := {g,i,k}
  have hs : R ⊆ F := insert_subset hg (insert_subset hi (singleton_subset_iff.mpr hk))
  have hc : R.card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  have hm {z} (h : z ∈ support k) : z ∈ occupied R :=
    support_subset_occupied (by simp [R] : k ∈ R) h
  have hg' : support g ⊆ occupied R :=
    support_subset_occupied (by simp [R] : g ∈ R)
  have hi' : support i ⊆ occupied R :=
    support_subset_occupied (by simp [R] : i ∈ R)
  have ht' : tri u v w ⊆ insert s(v,w) (occupied R) := by
    rw [tri_edges]
    exact insert_subset (mem_insert_of_mem (hg' (by simp [g,tri]))) (insert_subset
      (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem (hi' (by simp [i,tri])))))
  have page {z l p} (hz : s(z,l) ∈ occupied R) (hl : s(l,p) ∈ occupied R)
      (hp : s(z,p) ∈ occupied R) :
      tri z l p ∈ triangles G ∧ tri z l p ⊆ insert s(v,w) (occupied R) := by
    have edge {d} (hd : d ∈ occupied R) : d ∈ G.edgeSet := by
      obtain ⟨j,hj,hdj⟩ := mem_biUnion.mp hd
      exact h.feasible.support_edge (hs hj) hdj
    refine ⟨triangle_mem G (edge hz) (edge hl) (show G.Adj z p from edge hp).symm,?_⟩
    rw [tri_edges]
    exact Subset.trans (insert_subset hz (insert_subset hl (singleton_subset_iff.mpr hp)))
      (subset_insert _ _)
  obtain ⟨hp,hp'⟩ := page (hg' (by simp [g,tri] : s(v,a) ∈ g.biUnion id))
    (hm hab) (hg' (by simp [g,tri]))
  obtain ⟨hq,hq'⟩ := page (hi' (by simp [i,tri] : s(w,x) ∈ i.biUnion id))
    (hm hxy) (hi' (by simp [i,tri]))
  obtain ⟨hm',hm''⟩ := page (hg' (by simp [g,tri_edges] : s(u,a) ∈ support g))
    (hm hax) (hi' (by simp [i,tri_edges]))
  obtain ⟨hn,hn'⟩ := page (hg' (by simp [g,tri_edges] : s(u,b) ∈ support g))
    (hm hby) (hi' (by simp [i,tri_edges]))
  obtain ⟨huv,hvw,hwu⟩ := tri_distinct ht
  obtain ⟨hva,hab',hbv⟩ := tri_distinct hp
  obtain ⟨hwx,hxy',hyw⟩ := tri_distinct hq
  obtain ⟨hua,hax',hxu⟩ := tri_distinct hm'
  obtain ⟨hub,hby',hyu⟩ := tri_distinct hn
  obtain ⟨_,hay,hbx,_,hvx,hvy,haw,hbw⟩ := four_neq hd
  refine h.no_five (triangles_triple G) hs hc hr ht hp hq hm' hn ?_ ?_ ?_ ?_
    (union_subset (union_subset (union_subset (union_subset ht' hp') hq') hm'') hn')
  all_goals
    simp [tri_edges,huv,hvw,hwu,hab',hbv,hxy',hyw,hua,hax',hxu,hub,hby',hyu,
      hay,hbx,haw,hbw,huv.symm,hvw.symm,hwu.symm,hva.symm,hab'.symm,
      hwx.symm,hxy'.symm,hua.symm,hax'.symm,hxu.symm,hub.symm,hby'.symm,
      hyu.symm,hay.symm,hbx.symm,hvx.symm,hvy.symm,haw.symm,hbw.symm]

theorem IsFeasible.distinct_requests (h : IsFeasible (triangles G) F)
    (hg : g ∈ F) (hi : i ∈ F) (hgc : g.card = 2) (hic : i.card = 2)
    (hne : g ≠ i) (he : s(u,v) ∈ fixedEdges g) (hf : s(u,w) ∈ fixedEdges i)
    (hgd : d ∈ closings G g) (hid : d ∈ closings G i) : False := by
  induction d using Sym2.ind with | h a b =>
  have hdis := h.disjoint hg hi hne
  rw [(h.valid _ hg).source_at hgc he hgd,(h.valid _ hi).source_at hic hf hid] at hdis
  exact (four_neq hdis).1 rfl

/-- Two books based at the same vertex cannot request inputs from one book
if the triangle on their bases is available for insertion. -/
theorem IsOptimal.no_joint_target (h : IsOptimal (triangles G) F)
    (ht : tri u v w ∈ triangles G) (hr : s(v,w) ∉ occupied F)
    (hg : g ∈ F) (hi : i ∈ F) (hk : k ∈ F) (hne : g ≠ i)
    (hgc : g.card = 2) (hic : i.card = 2) (hkc : k.card = 2)
    (he : s(u,v) ∈ fixedEdges g) (hf : s(u,w) ∈ fixedEdges i)
    {d' : Sym2 V} (hgd : d ∈ closings G g) (hid : d' ∈ closings G i)
    (ha : d ∈ support k) (hx : d' ∈ support k) : False := by
  induction d using Sym2.ind with | h a b =>
  induction d' using Sym2.ind with | h x y =>
  obtain rfl := (h.feasible.valid _ hg).source_at hgc he hgd
  obtain rfl := (h.feasible.valid _ hi).source_at hic hf hid
  have hdis := h.feasible.disjoint hg hi hne
  obtain ⟨hax,hay,hbx,hby,_⟩ := four_neq hdis
  have hab := (show G.Adj a b from h.feasible.support_edge hk ha).ne
  have hxy := (show G.Adj x y from h.feasible.support_edge hk hx).ne
  rcases cross_pair (h.feasible.valid _ hk) hkc ha hx hab hxy hax hay hbx hby with
    ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact five h ht hr hg hi hdis hk ha hx h₁ h₂
  · have hyx : s(y,x) ∈ support k := by rw [Sym2.eq_swap]; exact hx
    exact five h ht hr hg (by rw [pair_comm]; exact hi) (by
      rw [pair_comm (tri u w y)]; exact hdis) hk ha hyx h₁ h₂

end Tuza
