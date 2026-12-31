import Tuza.LateBudget
import Tuza.ReserveView

/-! # The ordinary tail payment for a block class (§§3, 21)

On an input-free block an unpaid active incident mark requires
a majority matching the anchor. Flip the other three block bits
at once, leaving the crossing test unchanged. -/
namespace Tuza.ColorPlan.BlockKit
open Finset Sym2
open Credits (bit)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsFeasible (triangles G) F) (K : C.BlockKit)


open Classical in
def majorityBuy (X : Finset V) (x y : V) (c : V → Bool) :=
  if Cut.few X x c then ∅ else crossingPay s(x, y) c

theorem majority_mean {X : Finset V} (hx : x ∉ X) (hy : y ∉ X) (hc : X.card ≤ 3)
    (he : G.Adj x y) : (𝔼 c, ((majorityBuy X x y c).card : ℚ)) ≤ 1/4 := by
  let B (c) := ((majorityBuy X x y c).card : ℚ)
  have hh (c) : B c + B (Cut.switchOn X c) ≤ (crossingPay s(x, y) c).card := by
    have heq : crossingPay s(x, y) (Cut.switchOn X c) = crossingPay s(x, y) c := by
      simp [crossingPay, Cut.switchOn, hx, hy]
    rcases Cut.few_or_switch hx hc c with hu|hu <;>
      simp only [B, majorityBuy, heq, hu, ↓reduceIte, card_empty, Nat.cast_zero,
        zero_add, add_zero] <;>
      split <;> simp
  have hm := expect_le_expect (s := univ) (fun c _ => hh c)
  have hz : (𝔼 c, B (Cut.switchOn X c)) = 𝔼 c, B c :=
    Fintype.expect_bijective _ (Cut.switch_invol X).bijective _ _ fun _ => rfl
  rw [expect_add_distrib, hz, crossing_mean (show s(x, y) ∈ G.edgeSet from he)] at hm
  change (𝔼 c, B c) ≤ _
  linarith only [hm]

variable {i : C.B} {c : V → Bool} {σ : C.B → Fin 3}

theorem tag_zone (hi : k = C.extra i.val) (ht : C.Tag r k) : r ∈ C.zone i.val := by
  subst k
  rcases ht with ⟨hr, rfl⟩|⟨j, hj, he, hb⟩
  · exact False.elim (hr (C.block_subset_extended i.property (mem_insert_self _ _)))
  obtain hj' := C.injective i.property hj he
  subst j
  simpa [zone, i.property] using hb

include h in
theorem incident_point (I : C.Incidence S T e k) (hi : k = C.extra i.val) :
    ∃ x ∈ e, x ∈ (K.block i).points := by
  obtain ⟨ht, _, _, _, p, _, r, _, hk, rfl⟩ := I
  obtain ⟨x, hxe, hxr⟩ := common_vertex_in_triangle ht (by simp : e ∈ _) (by simp : r ∈ _)
  obtain ⟨y, rfl⟩ := mk_from_mem hxr
  exact ⟨_, hxe, ((K.on_block h i).mp (tag_zone hi hk)).1⟩

include h in
theorem local_paid (I : C.Incidence S T s(x, y) k) (hi : k = C.extra i.val)
    (hy : y ∉ (K.block i).points) (hn : ¬ K.secured false σ c T) :
    s(x, y) ∈ majorityBuy ((K.block i).points.erase x) x y c := by
  classical
  have he := (I.unpaid hn).1
  obtain ⟨ht, _, _, _, p, hp, r, _, hk, rfl⟩ := I
  have hr := Trial.red_same ht he (Bool.eq_false_iff.mpr
    (fun hh => hn ⟨p, by simp, .inl ⟨hp, hh⟩⟩))
  obtain ⟨v, hv, hvr⟩ := common_vertex_in_triangle ht (by simp : s(x, y) ∈ _) (by simp : r ∈ _)
  obtain ⟨w, rfl⟩ := mk_from_mem hvr
  have hz := tag_zone hi hk
  have hvb := ((K.on_block h i).mp hz).1
  obtain rfl : v = x := (Sym2.mem_iff.mp hv).resolve_right fun hh => hy (hh ▸ hvb)
  unfold majorityBuy
  split
  next hf =>
    have hu := (K.complete h i).few_paid hf (by rwa [K.edges] : s(v, w) ∈ _)
      (show c w = c v from (show c v = c w by simpa using hr).symm) (σ i)
    exact False.elim (hn ⟨_, by simp, .inr (mem_biUnion.mpr ⟨i, mem_univ _, hu⟩)⟩)
  simp [crossingPay, he]

include h in
theorem anchor_class (hs : {tri x y z} ∈ F)
    (hi : k = C.extra i.val) (hx : x ∈ (K.block i).points) :
    K.TailBudget (tri x y z) (fun _ a _ => a = k) 22 := by
  have hy : G.Adj x y := h.occupied_edges
    (IsFeasible.single_sub hs (by simp [tri] : s(x, y) ∈ _))
  have hz : G.Adj x z := h.occupied_edges (IsFeasible.single_sub hs (tip_edge x y z))
  have hyo : y ∉ (K.block i).points := fun hm =>
    blue_out h i (C.single_edge_blue h hs (by simp [tri] : s(x, y) ∈ _))
      ((K.on_block h i).mpr ⟨hx, hm, hy.ne⟩)
  have hzo : z ∉ (K.block i).points := fun hm =>
    blue_out h i (C.single_edge_blue h hs (tip_edge x y z))
      ((K.on_block h i).mpr ⟨hx, hm, hz.ne⟩)
  let X := (K.block i).points.erase x
  refine ⟨fun c _ => majorityBuy X x y c ∪ majorityBuy X x z c, ?_, ?_⟩
  · rintro c σ T e a I rfl hn
    refine not_disjoint_iff.mpr ⟨_, I.demand_mem, ?_⟩
    have hp := I.2.2.1
    rw [book_sides, mem_insert, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact mem_union_left _ (K.local_paid h I hi hyo hn)
    · exact mem_union_right _ (K.local_paid h I hi hzo hn)
    obtain ⟨v, hv, hvb⟩ := K.incident_point h I hi
    rcases Sym2.mem_iff.mp hv with rfl|rfl
    · exact False.elim (hyo hvb)
    exact False.elim (hzo hvb)
  have hu (c) : ((majorityBuy X x y c ∪ majorityBuy X x z c).card : ℚ) ≤
      (majorityBuy X x y c).card + ((majorityBuy X x z c).card : ℚ) :=
    by exact_mod_cast card_union_le _ _
  have hc := expect_le_expect (s := univ) (fun c _ => hu c)
  rw [expect_add_distrib] at hc
  have hX : X.card ≤ 3 := by unfold X; rw [card_erase_of_mem hx, (K.complete h i).four]
  have hm : x ∉ X := notMem_erase _ _
  simp only [Fintype.expect_const]
  linarith only [hc, majority_mean hm (fun h => hyo (mem_erase.mp h).2) hX hy,
    majority_mean hm (fun h => hzo (mem_erase.mp h).2) hX hz]

include h in
theorem whole_class (hs : {S} ∈ F) (k : Sym2 V) :
    K.TailBudget S (fun _ a _ => a = k) 22 := by
  by_cases hex : ∃ T e, C.Incidence S T e k
  case neg =>
    exact ⟨fun _ _ => ∅, by rintro _ _ _ _ _ I rfl; exact False.elim (hex ⟨_, _, I⟩), by simp⟩
  obtain ⟨T, e, I⟩ := hex
  by_cases hb : ∃ i : C.B, k = C.extra i.val
  · obtain ⟨i, hi⟩ := hb
    obtain ⟨x, hxe, hx⟩ := K.incident_point h I hi
    have he := I.2.2.1
    obtain ⟨a, b, d, _, _, _, rfl⟩ :=
      (mem_triangles G).mp ((h.valid _ hs).subset (mem_singleton_self _))
    rcases endpoint_of_tri he hxe with rfl|rfl|rfl
    · exact K.anchor_class h hs hi hx
    · rw [tri_rotate] at hs ⊢
      exact K.anchor_class h hs hi hx
    rw [tri_swap_last, tri_rotate] at hs ⊢
    exact K.anchor_class h hs hi hx
  have eq {r} (ht : C.Tag r k) : r = k :=
    ht.elim And.right (fun ⟨i, hi, he, _⟩ => False.elim (hb ⟨⟨i, hi⟩, he⟩))
  have hg : k ∈ G.edgeSet := by
    obtain ⟨ht, _, _, _, _, _, _, _, hk, rfl⟩ := I
    rw [←eq hk]
    exact triangle_subset_edges G ht (by simp)
  refine ⟨fun c _ => if Cut.same c k = true then {k} else ∅, ?_, ?_⟩
  · rintro c σ _ _ a J ha hn
    subst a
    have he := (J.unpaid hn).1
    obtain ⟨ht, _, _, _, p, hp, r, _, hk, rfl⟩ := J
    obtain rfl := eq hk
    have hr := Trial.red_same ht he (Bool.eq_false_iff.mpr
      (fun hh => hn ⟨p, by simp, .inl ⟨hp, hh⟩⟩))
    exact not_disjoint_iff.mpr ⟨r, by simp, by simp [hr]⟩
  simp only [Fintype.expect_const]
  have hh (c : V → Bool) :
      ((if Cut.same c k = true then ({k} : Finset _) else ∅).card : ℚ) =
      if Cut.same c k = true then 1 else 0 := by split <;> simp
  simp_rw [hh]
  rw [Cut.edge_half hg true]
  norm_num

end
end Tuza.ColorPlan.BlockKit
