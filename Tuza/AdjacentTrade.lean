import Tuza.Meets

/-! # Replacing a single and three books (§3.1)

The six-triangle exchange and the two table rows have the same score
comparison. After four new singles, the final two triangles can be
disjoint or form a single book.
-/

namespace Tuza.Adjacent
open Finset Sym2

variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)}
  {F : GroupFamily E} {X Y A B C D M N S : Finset E}
  {g i j : PageGroup E} {r q : E} {k l : ℕ}

/-- The score available on exactly the specified edges. -/
def Fits (H : Finset (Finset E)) (X : Finset E) (k : ℕ) : Prop :=
  ∃ R, IsFeasible H R ∧ occupied R = X ∧ k ≤ score R

theorem one (ha : A ∈ H) : Fits H A 3 :=
  ⟨{{A}},(show ValidGroup H {A} from .inl ⟨_,ha,rfl⟩).feasible,by simp,by simp [score_single]⟩

theorem Fits.add (h3 : TripleSystem H) (hx : Fits H X k) (hy : Fits H Y l)
    (hd : Disjoint X Y) : Fits H (X ∪ Y) (k+l) := by
  obtain ⟨P,hp,rfl,hkp⟩ := hx
  obtain ⟨Q,hq,rfl,hlq⟩ := hy
  obtain ⟨hf,he⟩ := hp.paste_score h3 hq hd
  exact ⟨_,hf,occupied_union P Q,he.symm ▸ Nat.add_le_add hkp hlq⟩

theorem six (h3 : TripleSystem H)
    (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H) (hd : D ∈ H) (hm : M ∈ H) (hn : N ∈ H)
    (hA : Disjoint A (B ∪ C ∪ D ∪ M ∪ N)) (hB : Disjoint B (C ∪ D ∪ M ∪ N))
    (hC : Disjoint C (D ∪ M ∪ N)) (hD : Disjoint D (M ∪ N))
    (hM : (M ∩ N).card = 1 ∨ Disjoint M N) :
    Fits H (A ∪ B ∪ C ∪ D ∪ M ∪ N) 16 := by
  have hp : Fits H (M ∪ N) 4 := by
    rcases hM with hM|hM
    · obtain ⟨hne,hv⟩ := single_book hm hn h3 hM
      exact ⟨_,hv.feasible,by simp,(score_book hne).ge⟩
    · obtain ⟨P,hp,ho,hc⟩ := (one hm).add h3 (one hn) hM
      exact ⟨_,hp,ho,by omega⟩
  simp only [union_assoc] at hA hB hC ⊢
  exact (one ha).add h3 ((one hb).add h3 ((one hc).add h3 ((one hd).add h3 hp hD) hC) hB) hA

/-- A single and three books have score at most fifteen, even if
two of the specified groups coincide. -/
theorem limit (h : IsOptimal H F) (h3 : TripleSystem H)
    (hs : {S} ∈ F) (hg : g ∈ F) (hi : i ∈ F) (hj : j ∈ F)
    (hr : r ∉ occupied F) (hq : q ∉ occupied F)
    (hx : X ⊆ insert r (insert q (S ∪ support g ∪ support i ∪ support j)))
    (hf : Fits H X 16) : False := by
  let R : GroupFamily E := {{S},g,i,j}
  have hsR : R ⊆ F := insert_subset hs (insert_subset hg (insert_subset hi (singleton_subset_iff.mpr hj)))
  have hc3 : ({g,i,j} : GroupFamily E).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  have hc4 : R.card ≤ 4 := (card_insert_le _ _).trans (Nat.add_le_add_right hc3 1)
  have hb : (books R).card ≤ 3 := by
    refine (card_le_card (show books R ⊆ {g,i,j} from ?_)).trans hc3
    intro m hm
    obtain ⟨hm,hc⟩ := mem_filter.mp hm
    exact (mem_insert.mp hm).resolve_left (fun he => by simp [he] at hc)
  have he : occupied R = S ∪ support g ∪ support i ∪ support j := by
    simp [R,occupied,union_assoc]
  obtain ⟨P,hp,rfl,h16⟩ := hf
  have hd := h.feasible.disjoint_parts hsR
  rw [← he] at hx
  have hcost := (h.exchange h3 hsR hp (Disjoint.mono_left hx
    (disjoint_insert_left.mpr ⟨fun ha => hr (occupied_mono sdiff_subset ha),
      disjoint_insert_left.mpr ⟨fun ha => hq (occupied_mono sdiff_subset ha),hd⟩⟩))).1
  unfold score at hcost h16
  omega

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {L : GroupFamily (Sym2 V)} {t U : Finset (Sym2 V)}
    {p p' k' : PageGroup (Sym2 V)} {e f : Sym2 V}
    {u v w : V}

theorem pool (h : IsFeasible (triangles G) L)
    (hs : {t} ∈ L) (hp : p ∈ L) (hp' : p' ∈ L) (hk : k' ∈ L)
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) :
    ∀ a ∈ insert e (insert f (t ∪ support p ∪ support p' ∪ support k')), a ∈ G.edgeSet := by
  intro a ha
  simp only [mem_insert,mem_union] at ha
  rcases ha with rfl|rfl|(((ha|ha)|ha)|ha)
  · exact he
  · exact hf
  · exact h.support_edge hs (by simpa using ha)
  · exact h.support_edge hp ha
  · exact h.support_edge hp' ha
  · exact h.support_edge hk ha

theorem in_pool (h : ∀ a ∈ U, a ∈ G.edgeSet) (hs : tri u v w ⊆ U) :
    tri u v w ∈ triangles G :=
  triangle_mem G (h _ (hs (mem_insert_self _ _))) (h _ (hs (by simp [tri] : s(v,w) ∈ _)))
    (h _ (hs (by simp [tri] : s(w,u) ∈ _)))

omit [Fintype V] in
theorem page_meet (hne : w ≠ u) {d : V} (hw : w ≠ v) (hd : w ≠ d) :
    (tri u v w ∩ tri u v d).card = 1 := by
  refine card_eq_one.mpr ⟨s(u,v),eq_singleton_iff_unique_mem.mpr ⟨by simp [tri],?_⟩⟩
  intro a ha
  obtain ⟨ha,hb⟩ := mem_inter.mp ha
  have hnot : w ∉ a := fun hm => by
    rcases endpoint_of_tri hb hm with h|h|h
    · exact hne h
    · exact hw h
    · exact hd h
  simp only [tri,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · rfl
  · exact False.elim (hnot (by simp))
  · exact False.elim (hnot (by simp))

end Tuza.Adjacent
