import Tuza.AdjacentFrame

/-! # The paired sources in Lemma 3.1

Two base contacts at a single have unoccupied red edges after the
relevant reorientations. If their two input requests leave no page
available at a common book, the inputs are opposite and the bases have
distinct endpoints on the single.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {S T U : Finset (Sym2 V)}
    {g i k : PageGroup (Sym2 V)}
    {u v w p q r s a b x y : V}

namespace Adjacent

omit [Fintype V] [DecidableEq V] in
private theorem permute (h : Away u a b x y) : Away u a b y x :=
  ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩

omit [Fintype V] [DecidableEq V] in
private theorem turn (h : Off u a b x) : Off u b a x := ⟨h.2.1,h.1,h.2.2⟩

/-- An input at each page incident to a common base vertex is impossible. -/
theorem adjacent (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (ht : pairBook a b x y ∈ books F)
    (A : Side G F S g (pairBook a b x y) u p r s(a,x))
    (B : Side G F S i (pairBook a b x y) v q s s(a,y))
    (hd : Disjoint (tri u p r) (tri v q s)) : False := by
  have hf := h.feasible
  have hrs := A.distinct_tip hf hs B hd
  have huv : u ≠ v := by
    rintro rfl
    obtain ⟨hg,hgc⟩ := mem_filter.mp A.source
    obtain ⟨hi,hic⟩ := mem_filter.mp B.source
    have hne : g ≠ i := by
      rintro rfl
      have he := card_le_one.mp ((hf.valid _ hg).closings_card hgc) _ A.closing _ B.closing
      have hxy := (corners hf ht).2.2.2.2.2
      rw [Sym2.eq_iff] at he
      grind only
    have h₁ := ((hf.valid _ hg).base_to_tip hgc A.base A.closing
      (by simp : u ∈ _) (by simp : a ∈ _)).2
    have h₂ := ((hf.valid _ hi).base_to_tip hic B.base B.closing
      (by simp : u ∈ _) (by simp : a ∈ _)).2
    exact disjoint_left.mp (hf.disjoint hg hi hne) h₁ h₂
  obtain ⟨w,rfl⟩ := single_form ((hf.valid _ hs).subset (mem_singleton_self _))
    A.demand B.demand huv
  have hg := A.source_shape hf
  have hi := B.source_shape hf
  obtain ⟨hu,hr⟩ := A.target_away hf ht
  obtain ⟨hv,hz⟩ := B.target_away hf ht
  have hro := off (A.off_single hf hs)
  have hso := off (B.off_single hf hs)
  have hwa := off (A.input_away hf hs (by simp : a ∈ _))
  have hwx := off (A.input_away hf hs (by simp : x ∈ _))
  have hwy := off (B.input_away hf hs (by simp : y ∈ _))
  have hw : Off w a x y := ⟨hwa.2.2.symm,hwx.2.2.symm,hwy.2.2.symm⟩
  have hp : p = v ∨ p = w := by
    have he := endpoint_of_tri A.demand (by simp : p ∈ _)
    exact he.resolve_left (tri_distinct A.contact).1.symm
  have hq : q = u ∨ q = w := by
    have he := endpoint_of_tri B.demand (by simp : q ∈ _)
    exact he.imp_right (fun h' => h'.resolve_left (tri_distinct B.contact).1.symm)
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
  · exact disjoint_left.mp hd (mem_insert_self _ _)
      (by rw [Sym2.eq_swap]; exact mem_insert_self _ _)
  · exact row_two h hs hg hi ht (away hu) (away hv) hw (away hr) (away hz)
      hro hso hrs A.contact B.contact A.red B.red
  · have hs' : {tri v q p} ∈ F := by rw [tri_swap]; exact hs
    have ht' : pairBook a b y x ∈ books F := by rw [pairBook,pair_comm]; exact ht
    exact row_two h hs' hi hg ht' (permute (away hv)) (permute (away hu))
      ⟨hw.1,hw.2.2,hw.2.1⟩ (permute (away hz)) (permute (away hr))
      (turn hso) (turn hro) hrs.symm B.contact A.contact B.red A.red
  · exact row_one h hs hg hi ht (away hu) (away hv) hw (away hr) (away hz)
      hro hso hrs A.contact B.contact A.red B.red

/-- Opposite requests cannot come from contacts whose bases have a common
endpoint in the single. -/
theorem same (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (ht : pairBook a b x y ∈ books F)
    (A : Side G F S g (pairBook a b x y) u p r s(a,x))
    (B : Side G F S i (pairBook a b x y) u q s s(b,y))
    (hd : Disjoint (tri u p r) (tri u q s)) : False := by
  have hf := h.feasible
  have hrs := A.distinct_tip hf hs B hd
  have hpq : p ≠ q := by
    rintro rfl
    exact disjoint_left.mp hd (mem_insert_self _ _) (mem_insert_self _ _)
  have hS := (hf.valid _ hs).subset (mem_singleton_self _)
  obtain ⟨l,m,n,_,_,_,rfl⟩ := (mem_triangles G).mp hS
  obtain ⟨w,hw⟩ := page_form A.demand
  have hq := B.demand
  rw [hw] at hq
  have hqw : q = w := ((endpoint_of_tri hq (by simp : q ∈ _)).resolve_left
    (tri_distinct B.contact).1.symm).resolve_left hpq.symm
  subst w
  rw [hw] at hs A B
  have ha := off (A.input_away hf hs (by simp : a ∈ _))
  have hx := off (A.input_away hf hs (by simp : x ∈ _))
  have hb := off (B.input_away hf hs (by simp : b ∈ _))
  have hy := off (B.input_away hf hs (by simp : y ∈ _))
  have hp : Away p a b x y := ⟨ha.2.1.symm,hb.2.1.symm,hx.2.1.symm,hy.2.1.symm⟩
  have hq' : Away q a b x y := ⟨ha.2.2.symm,hb.2.2.symm,hx.2.2.symm,hy.2.2.symm⟩
  obtain ⟨hu,hr⟩ := A.target_away hf ht
  have hz := (B.target_away hf ht).2
  exact common h hs (A.source_shape hf) ht (away hu) hp (away hr) (away hz)
    (off (A.off_single hf hs)) (off (B.off_single hf hs)) hrs (B.source_shape hf)
    hq' A.contact B.contact A.red B.red

end Adjacent

open Adjacent

variable {e₁ e₂ f₁ f₂ r₁ r₂ d₁ d₂ : Sym2 V}

/-- The final assertion of the geometric argument in §3.1. Once red edges
have been exposed, the two contacts alone force disjoint input edges and
disjoint source bases at a common target with no free page. The assumptions
that the contacts are disjoint and that both requests are nonfixed already
imply distinct demands, tips, sources and input edges. -/
theorem IsOptimal.opposite_inputs (h : IsOptimal (triangles G) F)
    (hs : {S} ∈ F) (ht : T ∈ triangles G) (hu : U ∈ triangles G) (hd : Disjoint T U)
    (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S)
    (ht₁ : T = {e₁,f₁,r₁}) (ht₂ : U = {e₂,f₂,r₂})
    (hr₁ : r₁ ∉ occupied F) (hr₂ : r₂ ∉ occupied F)
    (hg : g ∈ books F) (hi : i ∈ books F)
    (hf₁ : f₁ ∈ fixedEdges g) (hf₂ : f₂ ∈ fixedEdges i)
    (hc₁ : d₁ ∈ closings G g) (hc₂ : d₂ ∈ closings G i)
    (hk : k ∈ books F) (hn₁ : d₁ ∉ fixedEdges k) (hn₂ : d₂ ∉ fixedEdges k)
    (hp : ∀ t ∈ k, d₁ ∈ t ∨ d₂ ∈ t) :
    (∀ z ∈ d₁, z ∉ d₂) ∧ (∀ z ∈ f₁, z ∉ f₂) := by
  obtain ⟨u,p,r,rfl,rfl,rfl,rfl⟩ := named_contact ht ht₁
  obtain ⟨v,q,s,rfl,rfl,rfl,rfl⟩ := named_contact hu ht₂
  have hf := h.feasible
  have hkm := mem_filter.mp hk
  obtain ⟨a,b,x,y,rfl,rfl,h₂⟩ := (hf.valid _ hkm.1).two_requests hkm.2 hn₁ hn₂ hp
  have A : Side G F S g (pairBook a b x y) u p r s(a,x) :=
    ⟨ht,he₁,hr₁,hg,hf₁,hc₁,by simp [pairBook,tri_edges]⟩
  rcases h₂ with rfl|rfl
  · have B : Side G F S i (pairBook a b x y) v q s s(a,y) :=
      ⟨hu,he₂,hr₂,hi,hf₂,hc₂,by simp [pairBook,tri_edges]⟩
    exact False.elim (adjacent h hs hk A B hd)
  have B : Side G F S i (pairBook a b x y) v q s s(b,y) :=
    ⟨hu,he₂,hr₂,hi,hf₂,hc₂,by simp [pairBook,tri_edges]⟩
  have huv : u ≠ v := by
    rintro rfl
    exact same h hs hk A B hd
  have hrs := A.distinct_tip hf hs B hd
  have hrv : r ≠ v := by
    rintro rfl
    exact A.off_single hf hs ⟨_,by simpa using B.demand,by simp⟩
  have hsu : s ≠ u := by
    rintro rfl
    exact B.off_single hf hs ⟨_,by simpa using A.demand,by simp⟩
  obtain ⟨hab,_,hay,hbx,_,hxy⟩ := corners hf hk
  simp only [Sym2.mem_iff]
  grind only

end Tuza
