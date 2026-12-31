import Tuza.AdjacentRows
import Tuza.InputEdge

/-! # Labeling the two inputs and their sources (§3.1) -/

namespace Tuza
open Finset Sym2
open Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)}
    {g i k : PageGroup (Sym2 V)} {d f : Sym2 V}
    {u v w p q r s a b x y : V}

/-- With two nonfixed requests leaving no page free, orient the target so
the first request is ax and the other one is ay or by. -/
theorem ValidGroup.two_requests (h : ValidGroup (triangles G) k) (hk : k.card = 2)
    (hd : d ∉ fixedEdges k) (hf : f ∉ fixedEdges k)
    (hpage : ∀ t ∈ k, d ∈ t ∨ f ∈ t) :
    ∃ a b x y, k = pairBook a b x y ∧ d = s(a,x) ∧ (f = s(a,y) ∨ f = s(b,y)) := by
  obtain ⟨a,b,x,y,rfl,_,hint⟩ := h.shape hk
  have hi := hpage _ (by simp : tri a b x ∈ _)
  have hj := hpage _ (by simp : tri a b y ∈ _)
  have hn : ¬(d ∈ tri a b x ∧ d ∈ tri a b y) := by simpa [fixed_pair] using hd
  have hm : ¬(f ∈ tri a b x ∧ f ∈ tri a b y) := by simpa [fixed_pair] using hf
  rw [fixed_pair,hint,mem_singleton] at hd hf
  have align (l m) (h₁ : d ∈ tri a b l) (h₂ : f ∈ tri a b m)
      (h₃ : pairBook a b x y = pairBook a b l m) :
      ∃ a' b' l' m', pairBook a b x y = pairBook a' b' l' m' ∧
        d = s(a',l') ∧ (f = s(a',m') ∨ f = s(b',m')) := by
    simp only [book_sides,mem_insert,mem_singleton] at h₁ h₂
    have h₂' := h₂.resolve_left hf
    rcases h₁.resolve_left hd with h₁'|h₁'
    · exact ⟨a,b,l,m,h₃,h₁',h₂'⟩
    · refine ⟨b,a,l,m,h₃.trans ?_,h₁',h₂'.symm⟩
      unfold pairBook
      rw [tri_swap a b l,tri_swap a b m]
  rcases hi with hi | hi
  · exact align x y hi (hj.resolve_left fun hh => hn ⟨hi,hh⟩) rfl
  · exact align y x (hj.resolve_right fun hh => hm ⟨hi,hh⟩) hi (pair_comm _ _)

namespace Adjacent

/-- A contact whose blue partner edge is the base ur of a source book.
The single edge is up and the target contains the closing d. -/
structure Side (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) (S : Finset (Sym2 V))
    (g k : PageGroup (Sym2 V)) (u p r : V) (d : Sym2 V) : Prop where
  contact : tri u p r ∈ triangles G
  demand : s(u,p) ∈ S
  red : s(p,r) ∉ occupied F
  source : g ∈ books F
  base : s(u,r) ∈ fixedEdges g
  closing : d ∈ closings G g
  target : d ∈ support k

namespace Side
variable (A : Side G F S g k u p r d)

include A in
theorem input_away (h : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    {z : V} (hz : z ∈ d) : ¬ OnGroup {S} z :=
  h.input_off_single hs A.source A.base A.closing A.demand A.contact
    (by simp [tri]) (tip_edge _ _ _) hz

include A in
theorem target_away (h : IsFeasible (triangles G) F) (hk : k ∈ books F) :
    ¬ OnGroup k u ∧ ¬ OnGroup k r := by
  obtain ⟨hg,hgc⟩ := mem_filter.mp A.source
  obtain ⟨hk,hkc⟩ := mem_filter.mp hk
  have hn : g ≠ k := by
    rintro rfl
    exact (mem_closings.mp A.closing).2.1 A.target
  have hv := h.valid _ hg
  have hi := h.valid _ hk
  have hd := h.disjoint hg hk hn
  have hr : s(r,u) ∈ fixedEdges g := by rw [Sym2.eq_swap]; exact A.base
  exact ⟨fun hu => hv.no_joint_request hgc A.base A.closing hi hkc hu hd A.target,
    fun hu => hv.no_joint_request hgc hr A.closing hi hkc hu hd A.target⟩

include A in
theorem off_single (h : IsFeasible (triangles G) F) (hs : {S} ∈ F) :
    ¬ OnGroup {S} r := by
  obtain ⟨hg,hgc⟩ := mem_filter.mp A.source
  have hn : g ≠ {S} := by rintro rfl; simp at hgc
  have hdis : Disjoint (support g) (support {S}) := h.disjoint hg hs hn
  rw [support_singleton] at hdis
  rintro ⟨e,he,hr⟩
  rw [support_singleton] at he
  have hS := (h.valid _ hs).subset (mem_singleton_self _)
  obtain ⟨a,b,c,_,_,_,hS'⟩ := (mem_triangles G).mp hS
  have hd := A.demand
  rw [hS'] at hd he hdis
  exact disjoint_left.mp hdis (fixed_subset g A.base) (edge_of_endpoints
    (endpoint_of_tri hd (by simp : u ∈ s(u,p))) (endpoint_of_tri he hr)
    (tri_distinct A.contact).2.2.symm)

theorem source_shape (h : IsFeasible (triangles G) F)
    (A : Side G F S g k u p r s(a,x)) : pairBook u r a x ∈ F := by
  obtain ⟨hg,hgc⟩ := mem_filter.mp A.source
  rw [pairBook,← (h.valid _ hg).source_at hgc A.base A.closing]
  exact hg

include A in
theorem distinct_tip (h : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (B : Side G F S i k v q s f) (hd : Disjoint (tri u p r) (tri v q s)) : r ≠ s := by
  obtain ⟨z,hz,hz'⟩ := common_vertex_in_triangle
    ((h.valid _ hs).subset (mem_singleton_self _)) A.demand B.demand
  rintro rfl
  have edge {z l m} (he : z ∈ s(l,m)) : s(z,r) ∈ tri l m r := by
    rcases Sym2.mem_iff.mp he with rfl|rfl <;> simp [tri_edges]
  exact disjoint_left.mp hd (edge hz) (edge hz')

end Side

omit [Fintype V] in
theorem away (h : ¬ OnGroup (pairBook a b x y) u) : Away u a b x y := by
  simpa [pairBook,on_pair,Away] using h

omit [Fintype V] in
theorem off (h : ¬ OnGroup {tri u v w} r) : Off r u v w := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact h ⟨s(r,v),by simp [tri],by simp⟩
  · rintro rfl
    exact h ⟨s(u,r),by simp [tri],by simp⟩
  · rintro rfl
    exact h ⟨s(u,r),by simp [tri_edges],by simp⟩

theorem single_form (h : S ∈ triangles G) (hp : s(u,p) ∈ S) (hq : s(v,q) ∈ S)
    (huv : u ≠ v) :
    ∃ w, S = tri u v w := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := (mem_triangles G).mp h
  have he := edge_of_endpoints (endpoint_of_tri hp (by simp : u ∈ s(u,p)))
    (endpoint_of_tri hq (by simp : v ∈ s(v,q))) huv
  exact page_form he

end Adjacent
end Tuza
