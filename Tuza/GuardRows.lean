import Tuza.MeetsFive
import Tuza.Partners

/-! # Explicit exchanges for the target meeting the single (Lemma 6.4)

A list records each edge of a proposed replacement once. Concatenating
two lists adds their scores, provided the combined list has no repetitions.
This allows the three rows to be checked directly from their edges.
-/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {L M : List (Sym2 V)} {n m : ℕ}

/-- A replacement realizes the stated score using just its listed edges. -/
def Replacement (L : List (Sym2 V)) (n : ℕ) : Prop :=
  ∀ G : SimpleGraph V, L.Nodup → (∀ e ∈ L, e ∈ G.edgeSet) →
    ∃ A, IsFeasible (triangles G) A ∧ score A = n ∧ ∀ e ∈ occupied A, e ∈ L

theorem Replacement.join (hL : Replacement L n) (hM : Replacement M m) :
    Replacement (L ++ M) (n + m) := by
  intro G hn he
  obtain ⟨h₁,h₂,h₃⟩ := List.nodup_append.mp hn
  obtain ⟨A,ha,hna,hsa⟩ := hL G h₁ (fun e hm => he e (List.mem_append_left _ hm))
  obtain ⟨B,hb,hnb,hsb⟩ := hM G h₂ (fun e hm => he e (List.mem_append_right _ hm))
  have hd : Disjoint (occupied A) (occupied B) :=
    disjoint_left.mpr fun e hea heb => h₃ e (hsa e hea) e (hsb e heb) rfl
  refine ⟨_,ha.union hb hd,?_,?_⟩
  · rw [score_union (ha.disjoint_of_occupied (triangles_triple G) hd),hna,hnb]
  · rw [occupied_union]
    intro e hm
    exact List.mem_append.mpr ((mem_union.mp hm).imp (hsa e) (hsb e))

theorem Replacement.single (a b c : V) :
    Replacement [s(a,b),s(a,c),s(b,c)] 3 := by
  intro G _ he
  have ht : tri a b c ∈ triangles G := triangle_mem G
    (he s(a,b) (by simp)) (he s(b,c) (by simp)) (show G.Adj a c from he s(a,c) (by simp)).symm
  have hv : ValidGroup (triangles G) {tri a b c} := .inl ⟨_,ht,rfl⟩
  exact ⟨_,hv.feasible,score_single _,by simp [book_sides]⟩

theorem Replacement.book (a b c d : V) :
    Replacement [s(a,b),s(a,c),s(b,c),s(a,d),s(b,d)] 4 := by
  intro G hn he
  have ht : tri a b c ∈ triangles G := triangle_mem G
    (he s(a,b) (by simp)) (he s(b,c) (by simp)) (show G.Adj a c from he s(a,c) (by simp)).symm
  have hu : tri a b d ∈ triangles G := triangle_mem G
    (he s(a,b) (by simp)) (he s(b,d) (by simp)) (show G.Adj a d from he s(a,d) (by simp)).symm
  have hc : (tri a b c ∩ tri a b d).card = 1 := by
    refine card_eq_one.mpr ⟨s(a,b),?_⟩
    ext e
    simp only [book_sides,mem_inter,mem_insert,mem_singleton]
    simp only [List.nodup_cons,List.mem_cons] at hn
    grind only
  obtain ⟨hneq,hv⟩ := single_book ht hu (triangles_triple G) hc
  refine ⟨_,hv.feasible,score_book hneq,?_⟩
  intro e hm
  simp only [occupied_singleton,support_pair,mem_union,book_sides,mem_insert,mem_singleton] at hm
  simp only [List.mem_cons]
  grind only

/-- An improving replacement can use any free graph edge in addition
to the supports of the removed groups. -/
theorem IsOptimal.no_replacement {D : GroupFamily (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hd : D ⊆ F)
    (hL : Replacement L n) (hn : L.Nodup) (hcost : score D < n)
    (he : ∀ e ∈ L, e ∈ occupied D ∨ (e ∈ G.edgeSet ∧ e ∉ occupied F)) : False := by
  have hgraph (e) (hm : e ∈ L) : e ∈ G.edgeSet := by
    rcases he e hm with ho|hf
    · obtain ⟨i,hi,hei⟩ := mem_biUnion.mp ho
      exact h.feasible.support_edge (hd hi) hei
    exact hf.1
  obtain ⟨A,ha,hc,hsub⟩ := hL G hn hgraph
  have hdis : Disjoint (occupied A) (occupied (F \ D)) := by
    refine disjoint_left.mpr fun e hea heo => ?_
    rcases he _ (hsub _ hea) with ho|hf
    · exact disjoint_left.mp (h.feasible.disjoint_parts hd) ho heo
    exact hf.2 (occupied_mono sdiff_subset heo)
  exact hcost.not_ge (hc ▸ (h.exchange (triangles_triple G) hd ha hdis).1)

/-- Two old singles and three old books score at most eighteen. -/
theorem IsOptimal.no_guard_row {S T : Finset (Sym2 V)} {i j P : PageGroup (Sym2 V)}
    {r s t : Sym2 V}
    (h : IsOptimal (triangles G) F) (hs : {S} ∈ F) (ht : {T} ∈ F)
    (hi : i ∈ F) (hj : j ∈ F) (hp : P ∈ F)
    (hr : r ∈ G.edgeSet ∧ r ∉ occupied F)
    (hs' : s ∈ G.edgeSet ∧ s ∉ occupied F)
    (ht' : t ∈ G.edgeSet ∧ t ∉ occupied F)
    (hL : Replacement L 20) (hn : L.Nodup)
    (he : ∀ e ∈ L, e ∈ S ∨ e ∈ T ∨ e ∈ support i ∨ e ∈ support j ∨ e ∈ support P ∨
      e = r ∨ e = s ∨ e = t) : False := by
  let D : GroupFamily (Sym2 V) := {{S},{T},i,j,P}
  have hd : D ⊆ F := insert_subset hs (insert_subset ht
    (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hp))))
  have hcost : score D < 20 := by
    have hD : D.card ≤ 5 := (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_three 1)) 1)
    have hb : (books D).card ≤ 3 := by
      refine (card_le_card (show books D ⊆ {i,j,P} from ?_)).trans card_le_three
      intro a ha
      obtain ⟨ha,hac⟩ := mem_filter.mp ha
      simp only [D,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|ha
      · simp at hac
      · simp at hac
      · simpa only [mem_insert,mem_singleton] using ha
    unfold score
    omega
  apply h.no_replacement hd hL hn hcost
  intro e hm
  rcases he e hm with h₁|h₂|h₃|h₄|h₅|rfl|rfl|rfl
  · exact .inl (IsFeasible.single_sub (by simp [D] : {S} ∈ D) h₁)
  · exact .inl (IsFeasible.single_sub (by simp [D] : {T} ∈ D) h₂)
  · exact .inl (support_subset_occupied (by simp [D] : i ∈ D) h₃)
  · exact .inl (support_subset_occupied (by simp [D] : j ∈ D) h₄)
  · exact .inl (support_subset_occupied (by simp [D] : P ∈ D) h₅)
  · exact .inr hr
  · exact .inr hs'
  · exact .inr ht'

end Tuza
