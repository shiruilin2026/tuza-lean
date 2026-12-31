import Tuza.ThirdCombined
import Tuza.MultipleSmall
import Tuza.LateLengths

/-! # Actual tail policies for every multiple-addition site -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace MultipleLengths
variable (A : C.MultipleLengths u v x) (hg : C.fullTriangles s(u,v) = ∅)
include A hg

omit A in
theorem where_paid (I : C.Incidence (tri u v x) T e k) : e = s(u,x) ∨ e = s(v,x) := by
  have he := I.2.2.1
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|he
  · have ht := I.full
    rw [hg] at ht
    exact (notMem_empty _ ht).elim
  exact he

include h
theorem two_home (K : C.BlockKit) (hb : (C.baseTriangles s(u,x)).card = 2) :
    K.HomeCost (tri u v x) (165/4) := by
  obtain ⟨P,hp,hq⟩ := A.two_tail h hb
  refine ⟨fun c _ => P c,?_,by simpa using hq⟩
  intro c σ T e k I _ hu
  exact (hp c e (where_paid hg I) T I.full).resolve_left (by
    rintro ⟨p,hp,ha⟩
    exact hu ⟨p,hp,.inl ha⟩)

include hinj
theorem many_home (K : C.BlockKit) (hb : 3 ≤ (C.baseTriangles s(u,x)).card) :
    K.HomeCost (tri u v x) (319/8) := by
  let B (c : V → Bool) : Edges V := if Cut.same c s(u,x) = false then {s(u,x)} else ∅
  have he := triangle_subset_edges G ((h.feasible.valid _ A.single).subset
    (mem_singleton_self _)) (A.arms h).2.1
  have hm : (𝔼 c, ((B c).card : ℚ)) = 1/2 := by
    rw [← Cut.edge_half he false]
    refine expect_congr rfl fun c _ => ?_
    cases hc : Cut.same c s(u,x) <;> simp only [B,hc,↓reduceIte,Bool.true_eq_false,card_singleton,card_empty,Nat.cast_one,Nat.cast_zero]
  refine ⟨fun c σ => B c ∪ K.payFull s(v,x) σ c,?_,?_⟩
  · intro c σ T e k I _ hu hd
    rcases where_paid hg I with rfl|rfl
    · exact disjoint_left.mp hd I.demand_mem (mem_union_left _ (by simp only [B,(I.unpaid hu).1,↓reduceIte,mem_singleton]))
    exact K.payFull_hits I σ c hu (hd.mono_right subset_union_right)
  have hq : (𝔼 c, 𝔼 σ, (((B c ∪ K.payFull s(v,x) σ c).card) : ℚ)) ≤
      (𝔼 c, ((B c).card : ℚ)) + 𝔼 c, 𝔼 σ, ((K.payFull s(v,x) σ c).card : ℚ) := by
    rw [← expect_add_distrib]
    refine expect_le_expect fun c _ => ?_
    rw [← Fintype.expect_const (ι := C.B → Fin 3) ((B c).card : ℚ),← expect_add_distrib]
    exact expect_le_expect fun σ _ => by exact_mod_cast card_union_le _ _
  linarith only [A.tail_bill h hinj K hb,hm,hq]

def lengthPrice (C : ColorPlan G F) (e : Sym2 V) : ℚ :=
  22 * (1 - halfPow (C.fullTriangles e).card)

def tailPrice (C : ColorPlan G F) (f g : Sym2 V) : ℚ :=
  min (if (C.baseTriangles g).card = 2 then 165/4 else 319/8)
    (lengthPrice C g + lengthPrice C f)

omit A h hinj hg in
theorem tail_cap (C : ColorPlan G F) (f g : Sym2 V) : tailPrice C f g ≤ 165/4 := by
  exact (min_le_left _ _).trans (by split <;> norm_num)

omit A h hinj hg in
theorem length_cap (C : ColorPlan G F) (f : Sym2 V) (hn : (C.fullTriangles f).card ≤ N) :
    lengthPrice C f ≤ 22 * (1 - halfPow N) :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left (Credits.halfPow_anti hn) _) (by norm_num)

omit h hinj hg in
theorem short_cap (hb : (C.baseTriangles s(u,x)).card = 2)
    (hf : (C.fullTriangles s(v,x)).card ≤ 6) : tailPrice C s(v,x) s(u,x) ≤ 41 := by
  have hh : C.fullTriangles s(u,x) ⊆ C.basicTriangles s(u,x) ∪ C.baseTriangles s(u,x) :=
    fun _ ht => mem_union.mpr (A.short_list ht)
  have hc := (card_le_card hh).trans (card_union_le _ _)
  rw [hb,A.short] at hc
  exact (min_le_right _ _).trans ((add_le_add (length_cap C _ hc) (length_cap C _ hf)).trans
    (by decide +kernel))

theorem home (K : C.BlockKit) : K.HomeCost (tri u v x) (tailPrice C s(v,x) s(u,x)) := by
  unfold tailPrice
  rcases min_choice (if (C.baseTriangles s(u,x)).card = 2 then (165:ℚ)/4 else 319/8)
    (lengthPrice C s(u,x) + lengthPrice C s(v,x)) with hm|hm <;> rw [hm]
  · split
    · exact A.two_home h hg K (by assumption)
    exact A.many_home h hinj hg K (by have := A.bases; omega)
  obtain ⟨B,hB,hc⟩ := (K.by_length h.feasible A.single (A.arms h).2.1 le_rfl).union
    (K.by_length h.feasible A.single (A.arms h).1 le_rfl)
  exact ⟨B,fun c σ T e k I _ => hB c σ T e k I (where_paid hg I),hc⟩

end MultipleLengths
end
end Tuza.ColorPlan
