import Tuza.Late21Repeated

/-! # The short boundary of an ungrouped growing triple -/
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

def Solo (C : ColorPlan G F) (S : Edges V) (U : Finset (Edges V)) (q n : ℝ) : Prop :=
  ∃ (P : C.TicketSite S) (Y : C.MarkBuy) (u : C.MarkTally),
    (∀ j, (P.request j).role = .late ∧ (P.request j).paired = false) ∧
    C.MarkBound Y u 8 n ∧
    C.tallyWeight u + P.fee ≤ q ∧
    ∀ (K : C.BlockKit) b σ c T f k, C.Incidence S T f k →
      ¬ K.secured b σ c T → Disjoint T (Y b σ c) → P.Due T b c ∨ T ∈ U

theorem Solo.pool {E : Finset (Edges V)} (U : Edges V → Finset (Edges V)) (q n : Edges V → ℝ)
    (H : ∀ S ∈ E, Solo C S (U S) (q S) (n S)) :
    RequestAccount C E (E.biUnion U) (∑ S ∈ E, q S) (∑ S ∈ E, n S) := by
  choose P Y u hP hY hu hc using fun i : E => H i i.property
  rw [←sum_coe_sort E q,←sum_coe_sort E n]
  refine ⟨P,_,_,hP,MarkBound.pack (Y := Y) (u := u) hY,?_,?_⟩
  · rw [C.tally_sum,Rat.cast_sum,←sum_add_distrib]
    exact sum_le_sum (fun i _ => hu i)
  intro K b σ c i T f k I hn hd
  exact (hc i K b σ c T f k I hn (hd.mono_right
    (subset_biUnion_of_mem (fun i => Y i b σ c) (mem_univ i)))).imp_right
      fun ht => mem_biUnion.mpr ⟨_,i.property,ht⟩

end LatePair

namespace Growing21
open LatePair
variable (A : C.Growing21 a x y u v)
include h A

theorem old_short (I : C.Incidence (tri a x y) T e k)
    (hn : ¬K.secured b σ c T) (hr : s(a,u) ∈ T) :
    (T = {s(a,x),s(x,u),s(a,u)} ∧ act s(a,x) s(x,u) c) ∨
    (T = {s(a,y),s(y,u),s(a,u)} ∧ act s(a,y) s(y,u) c) := by
  obtain ⟨p,hp,t,rfl,_,ha,_⟩ := Requests.uncovered K b σ c I hn h.feasible
  have hout := C.red_out h.feasible (show C.Red s(a,u) from .inl A.one.first.basic.1)
  rw [mem_insert,mem_insert,mem_singleton] at hr
  obtain rfl := (hr.resolve_left
    (ne_of_mem_of_not_mem (mem_sdiff.mp I.2.2.2.1).1 hout).symm).resolve_left
      (ne_of_mem_of_not_mem (mem_sdiff.mp hp).1 hout).symm
  have he : e ≠ s(x,y) := by
    rintro rfl
    obtain ⟨j,m,l,he,_,hr,_⟩ := named_contact I.1 rfl
    exact (A.red_actual h).2 m (by rw [hr]; simp) (by rw [he]; simp)
  obtain ⟨hx,hy⟩ := A.basic_vertices h.feasible
  rw [tri_edges] at hx hy
  rcases ClassZ.sides I.2.2.1 he with rfl|rfl
  · obtain rfl := partner_of_same_red I.1 hx
    exact .inl ⟨rfl,ha⟩
  obtain rfl := partner_of_same_red I.1 hy
  exact .inr ⟨rfl,ha⟩

theorem second_request :
    ∃ S, C.PriorityJoin (tri a x y) S s(a,y) s(y,u) s(a,u) := by
  obtain ⟨d,hd,_,hy,_,ht⟩ := A.one.paired_red h.feasible
  obtain rfl : u = d := by simp only [Sym2.eq_iff] at hd; grind only
  obtain ⟨S,hS,_,hs⟩ := C.base_loose_single h A.one.single A.one.left A.one.right
    A.one.fg A.added hy (a := s(a,u)) (.inl ⟨A.one.first.basic.1,rfl⟩) ht (A.one.distinct h)
  exact ⟨S,A.one.single,hS,A.one.right,hs,A.one.first.basic.1,ht⟩

theorem first_request (ht : T ∈ C.baseTriangles s(x,y)) :
    ∃ S, C.PriorityJoin (tri a x y) S s(a,x) s(x,u) s(a,u) := by
  obtain ⟨k,hk⟩ := base_triangles_nonempty ⟨_,ht⟩
  obtain ⟨d,hd,hx,_,ht,_⟩ := A.one.paired_red h.feasible
  obtain rfl : u = d := by simp only [Sym2.eq_iff] at hd; grind only
  obtain ⟨S,hS,_,hs⟩ := C.base_loose_single h A.one.single A.one.long A.one.left
    A.one.ef hk hx (a := s(a,u)) (.inl ⟨A.one.first.basic.1,rfl⟩) ht (A.one.long_key h hk).1.symm
  exact ⟨S,A.one.single,hS,A.one.left,hs,A.one.first.basic.1,ht⟩

theorem no_second (hn : C.baseTriangles s(x,y) = ∅) :
    Solo C (tri a x y) {{s(a,y),s(y,u),s(a,u)}} (145/2) 2 := by
  obtain ⟨P,Y,hP,hY,hu,hc⟩ := A.no_ticket h hn
  let D := Requests.paired Unit s(a,x) s(x,u) s(a,u)
  let Z : C.MarkBuy := fun b _ => D b (fun _ => 0)
  have hl : ∀ σ, Cut.Reads 4 (Z true σ) :=
    fun _ => Requests.buy_local (Requests.act_local _ _) _
  have hY' := MarkBound.exact_size (C := C) (A := Y) (d := 8) (fun σ => (hY σ).map Finset.card)
  have hz := MarkBound.exact_size (C := C) (A := Z) (d := 4) (fun σ => (hl σ).map Finset.card)
  refine ⟨P,_,_,hP,(hY'.union hz).relax (by decide) (by norm_num),?_,?_⟩
  · rw [C.tally_add,C.tally_exact,C.tally_exact]
    have hx := (A.basic_vertices h.feasible).1
    rw [tri_edges] at hx
    have hp : markBill (C := C) Z = 29/2+29/2 :=
      (fixed_cost D (by intros; rfl)).trans (Requests.paired_bill Unit hx)
    have hw : markBill (C := C) Y + markBill (C := C) Z + P.fee ≤ 145/2 := by
      linarith only [hu,hp]
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hw
  intro K b σ c T f k I hK hd
  obtain ⟨h₁,h₂⟩ := disjoint_union_right.mp hd
  by_cases hr : s(a,u) ∈ T
  · rcases A.old_short h I hK hr with ⟨_,ha⟩|⟨ht,_⟩
    · exact (disjoint_left.mp h₂ hr (mem_buy ha)).elim
    exact .inr (mem_singleton.mpr ht)
  refine .inl (hc K b σ c _ true T f k I hK (Subset.refl _) ?_ h₁)
  unfold Cut.redPayment
  split <;> simp [hr]

include hi in
theorem with_second (ht : T ∈ C.baseTriangles s(x,y)) :
    Solo C (tri a x y) {{s(a,x),s(x,u),s(a,u)},{s(a,y),s(y,u),s(a,u)}} (115/2) 1 := by
  obtain ⟨P,Y,hP,hY,hu,hc⟩ := A.with_ticket h hi ht
  refine ⟨P,Y,_,hP,MarkBound.exact_size (fun σ => (hY σ).map Finset.card),?_,?_⟩
  · rw [C.tally_exact]
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hu
  intro K b σ c T f k I hK hd
  by_cases hr : s(a,u) ∈ T
  · exact .inr (by rw [mem_insert,mem_singleton]; exact (A.old_short h I hK hr).imp And.left And.left)
  refine .inl (hc K b σ c _ true T f k I hK (Subset.refl _) ?_ hd)
  unfold Cut.redPayment
  split <;> simp [hr]

end Growing21
end
end Tuza.ColorPlan
