import Tuza.Late21Ticket
import Tuza.BulkRegister

/-! # Simultaneous red groups across G and Z (§§21 and 23)

Groups are taken in one set of sites. Every nontrivial fibre of the
paired-red map has one red purchase, testing at most six bits. The old
long demand and the new short option share a separate account at each
member. Each mixed nomination has the fee 14, included in the price
of the member, with the per-base fee still reserved for the register.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open Tuza.Requests (act buy mem_buy Gpayment Gsecond twoRed)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g r t k l p q : Sym2 V}
    {a x y u v w z : V} {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace LatePair
include h hi

theorem long_account (W : C.LatePair S e r) : LongAccount C S e r 58 := by
  cases W with
  | @grows a x y u v A =>
    by_cases hb : C.baseTriangles s(x,y) = ∅
    · exact (A.no_ticket h hb).mono (by norm_num)
    obtain ⟨T,hT⟩ := nonempty_iff_ne_empty.mpr hb
    exact (A.with_ticket h hi hT).mono (by norm_num)
  | @fan a x y u Z =>
    let W : C.FanWitness (tri a x y) s(x,y) s(a,u) := ⟨Z.single,_,_,_,_,rfl,rfl,rfl,Z.lengths⟩
    let Y := Requests.long Unit s(x,y)
    refine ⟨TicketSite.nil C Z.single,fun b _ => Y b (fun _ => 0),
      fun j => False.elim (notMem_empty _ j.property),
      fun _ => (Requests.long_local _ _ _).mono (by decide),?_,?_⟩
    · rw [fixed_cost Y (by intros; rfl),TicketSite.nil_fee,add_zero]
      exact (Requests.long_bill Unit
        (tri_distinct ((h.feasible.valid _ Z.single).subset (mem_singleton_self _))).2.1.symm).le
    intro K b σ c D wide T f k I hu ha hm hd
    apply False.elim
    apply W.protection h hi I hu ha wide
    rw [disjoint_union_right]
    refine ⟨hd.mono_right ?_,hm⟩
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    obtain rfl := mem_singleton.mp (Cut.mem_prune.mp h₁).1
    exact mem_buy h₂

omit h hi
variable {E : Finset (Edges V)} (L R : Edges V → Sym2 V)

/-- Actual graph sites and their late-ticket obligations before
they are combined with other users of the same released bases. -/
def Account (C : ColorPlan G F) (E : Finset (Edges V)) : Prop :=
  ∃ (P : ∀ i : E, C.TicketSite i.val) (Y : C.MarkBuy) (u : C.MarkTally),
    (∀ i j, ((P i).request j).role = .late ∧ ((P i).request j).paired = false) ∧
    C.MarkBound Y u 8 (3/2 * E.card) ∧
    C.tallyWeight u + (∑ i, (P i).fee : ℚ) ≤ 86 * E.card ∧
    ∀ (K : C.BlockKit) b σ c (i : E) T f k, C.Incidence i.val T f k →
      ¬ K.secured b σ c T → Disjoint T (Y b σ c) → (P i).Due T b c

def points (E : Finset (Edges V)) (r : Sym2 V) :=
  Cut.endpoints ((Requests.groupAt E R r).image L)

def sharedRed (E : Finset (Edges V)) (r : Sym2 V) : C.MarkBuy :=
  fun _ _ => Cut.redPayment r (points L R E r) (decide (3 ≤ (Requests.groupAt E R r).card))

omit [Fintype V] in
theorem points_card (E : Finset (Edges V)) (r : Sym2 V) :
    (points L R E r).card ≤ 2 * (Requests.groupAt E R r).card :=
  (Cut.endpoints_card _).trans (Nat.mul_le_mul_left _ card_image_le)

omit [Fintype V] in
theorem points_at (hS : S ∈ E) : (L S).toFinset ⊆ points L R E (R S) :=
  subset_biUnion_of_mem Sym2.toFinset (mem_image_of_mem L (mem_filter.mpr ⟨hS,rfl⟩))

variable (H : ∀ S ∈ E, C.LatePair S (L S) (R S))
    (hn : ∀ r ∈ E.image R, 2 ≤ (Requests.groupAt E R r).card)

omit [Fintype V] in
include hn in
theorem group_count :
    (∑ r : E.image R, (Requests.groupAt E R r.val).card) = E.card ∧
    2 * (E.image R).card ≤ E.card := by
  have hh : (∑ r : E.image R, (Requests.groupAt E R r.val).card) = E.card := by
    rw [sum_coe_sort (E.image R) (fun r => (Requests.groupAt E R r).card)]
    exact (card_eq_sum_card_fiberwise (fun _ hS => mem_image_of_mem R hS)).symm
  have hu := sum_le_sum (s := univ) fun r (_ : r ∈ (univ : Finset (E.image R))) => hn r r.property
  rw [hh,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_comm] at hu
  exact ⟨hh,hu⟩

include h H hn in
theorem red_bound (r : E.image R) :
    markBill (C := C) (sharedRed (C := C) L R E r.val) ≤
      28 * (Requests.groupAt E R r.val).card := by
  obtain ⟨S,hS,hs⟩ := mem_image.mp r.property
  have he : r.val ∈ G.edgeSet := hs ▸ ((H _ hS).red_actual h).1
  have hoff : ∀ p ∈ r.val, p ∉ points L R E r.val := by
    intro p hp hm
    obtain ⟨e,he,hp'⟩ := mem_biUnion.mp hm
    obtain ⟨T,hT,rfl⟩ := mem_image.mp he
    obtain ⟨hT,hr⟩ := mem_filter.mp hT
    exact ((H _ hT).red_actual h).2 p (hr.symm ▸ hp) (mem_toFinset.mp hp')
  have hh := Cut.red_group he hoff (hn r r.property) (points_card L R E r)
  simp only [markBill,sharedRed,Fintype.expect_const]
  linarith only [hh]

include h hi H hn in
theorem grouped_account : Account C E := by
  choose P Y hP hY hp hy using fun i : E => (H _ i.property).long_account h hi
  let Z := fun r : E.image R => sharedRed (C := C) L R E r.val
  let U : C.MarkTally := fun b σ c => ∑ r, ((Z r b σ c).card : ℝ)
  let W : C.MarkTally := fun b σ c => ∑ i, ((Y i b σ c).card : ℝ)
  have hu : C.MarkBound (MarkBuy.pack Z) U 6 (E.image R).card := by
    have hh := MarkBound.pack (C := C) (Y := Z)
      (fun r => MarkBound.exact_size (fun _ => (Cut.red_local
        (points_card L R E r) r.val).map Finset.card))
    simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] using hh
  have hw : C.MarkBound (MarkBuy.pack Y) W 8 E.card := by
    have hh := MarkBound.pack (C := C) (Y := Y)
      (fun i => MarkBound.exact_size (fun σ => (hY i σ).map Finset.card))
    simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] using hh
  obtain ⟨hcard,hcount⟩ := group_count R hn
  refine ⟨P,_,_,hP,(hu.union hw).relax (by decide) ?_,?_,?_⟩
  · have hh : 2 * ((E.image R).card : ℝ) ≤ E.card := by exact_mod_cast hcount
    linarith only [hh]
  · rw [C.tally_add]
    have hz : (∑ r, markBill (C := C) (Z r)) ≤ 28 * E.card := by
      have hh := sum_le_sum (s := univ) fun r _ => red_bound h L R H hn r
      rw [← mul_sum,← Nat.cast_sum,hcard] at hh
      exact hh
    have ht : (∑ i, markBill (C := C) (Y i)) + (∑ i, (P i).fee) ≤ 58 * E.card := by
      have hh := sum_le_sum (s := univ) fun i _ => hp i
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm] at hh
      exact hh
    have hc : (∑ r, markBill (C := C) (Z r)) + (∑ i, markBill (C := C) (Y i)) +
        (∑ i, (P i).fee) ≤ 86 * E.card := by linarith only [hz,ht]
    unfold U W
    rw [C.tally_sum,C.tally_sum]
    simp_rw [C.tally_exact]
    exact_mod_cast hc
  intro K b σ c i T f k I hu hd
  let r : E.image R := ⟨R i.val,mem_image_of_mem _ i.property⟩
  obtain ⟨hz,hw⟩ := disjoint_union_right.mp hd
  exact hy i K b σ c _ (decide (3 ≤ (Requests.groupAt E R r.val).card)) T f k I hu
    (points_at L R i.property)
    (hz.mono_right (subset_biUnion_of_mem (fun j => Z j b σ c) (mem_univ r)))
    (hw.mono_right (subset_biUnion_of_mem (fun j => Y j b σ c) (mem_univ i)))

end LatePair
end
end Tuza.ColorPlan
