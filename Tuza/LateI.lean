import Tuza.LateSingleton
import Tuza.DemandPayment

/-! # Class I as an actual nonregular site payment (§21)

With no growth on either short list, one spoke partner rules out
long bases. Pay the common red once, pay the long demand on activation
on heads, and take its crossing on tails. -/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open Credits (bit)
open scoped BigOperators
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {e f g p q r t k : Sym2 V} {S T : Finset (Sym2 V)}

theorem branch_charge (I : Type*) [DecidableEq I] [Fintype I]
    (P : Bool → Event V) :
    charge (I := I) (fun b _ c => P b c) = 72 * mass (P true) + 44 * mass (P false) := by
  unfold charge price
  simp only [Fintype.expect_const]
  exact branches (fun b => mass (P b))

theorem cross_price (he : e ∈ G.edgeSet) : mass (crossing e) = 1/2 := by
  induction e using Sym2.ind with | h a b =>
  exact cross_mean (show G.Adj a b from he).ne.symm

def longI (I : Type*) (e p : Sym2 V) : Purchase I V :=
  buy (fun coin _ c => if coin then act e p c else crossing e c) e

theorem longI_bill (I : Type*) [DecidableEq I] [Fintype I]
    (ht : {e, p, t} ∈ triangles G) :
    bill (longI I e p) = 40 := by
  rw [longI, bill_buy, branch_charge I (fun b c => if b then act e p c else crossing e c)]
  change 72 * mass (act e p) + 44 * mass (crossing e) = _
  rw [activation ht, cross_price (triangle_subset_edges G ht (by simp : e ∈ _))]
  norm_num

theorem uncovered (K : C.BlockKit) (coin : Bool) (σ : C.B → Fin 3)
    (c : V → Bool) (H : C.Incidence S T e k) (hn : ¬ K.secured coin σ c T)
    (h : IsFeasible (triangles G) F) :
    ∃ d ∈ C.blue, ∃ l, T = {e, d, l} ∧ C.Red l ∧ act e d c ∧ T ∈ C.fullTriangles e ∧
      (coin = true → l ∉ extended G F) := by
  obtain ⟨ht, _, _, he, d, hd, l, hl, _, rfl⟩ := H
  have ha : act e d c := by
    exact ⟨Bool.eq_false_iff.mpr (fun hh => hn ⟨_, by simp, .inl ⟨he, hh⟩⟩),
      Bool.eq_false_iff.mpr (fun hh => hn ⟨_, by simp, .inl ⟨hd, hh⟩⟩)⟩
  refine ⟨_, hd, _, rfl, hl, ha, C.mem_fullTriangles.mpr ⟨ht, _, hd, _, hl, rfl⟩, ?_⟩
  rintro rfl
  exact hl.resolve_right fun hm => hn ⟨_, by simp, .inr
    (K.paid_head h σ hm (red_same ht c ha))⟩

theorem sole_presentation (h : IsFeasible (triangles G) F) (hs : {S} ∈ F) (he : e ∈ S)
    (A : C.OneBasic e r) (ht : {e, p, r} ∈ triangles G)
    (hq : q ∈ C.blue) (hu : {e, q, t} ∈ C.basicTriangles e) : q = p ∧ t = r := by
  obtain ⟨d, hd, heq⟩ := A.only hu
  have hr : r ∈ ({e, q, t} : Finset _) := by rw [heq]; simp
  have hn := C.red_out h (show C.Red r from .inl A.basic.1)
  rw [mem_insert, mem_insert, mem_singleton] at hr
  obtain rfl := (hr.resolve_left (ne_of_mem_of_not_mem
    (IsFeasible.single_sub (C.single_ordinary hs) he) hn).symm).resolve_left
    (ne_of_mem_of_not_mem (mem_sdiff.mp hq).1 hn).symm
  exact ⟨partner_of_same_red (C.mem_basicTriangles.mp hu).1 ht, rfl⟩

theorem longI_hit (K : C.BlockKit) (coin : Bool) (σ : C.B → Fin 3) (c : V → Bool)
    (H : C.Incidence S T e k) (hn : ¬ K.secured coin σ c T)
    (h : IsFeasible (triangles G) F) (A : C.OneBasic e t)
    (ht : {e, p, t} ∈ triangles G) (hb : C.baseTriangles e = ∅) (I : Type*) (s : Draw I) :
    Hits (longI I e p coin s c) T := by
  obtain ⟨d, hd, l, rfl, hl, ha, hu, hx⟩ := uncovered K coin σ c H hn h
  refine ⟨e, mem_buy ?_, by simp⟩
  cases coin
  · exact ha.1
  have hm : d ∉ bases (F \ C.B) := by
    intro hm
    obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hm
    have hi' := C.released_base hi hd hm
    obtain ⟨b, hb', _⟩ := C.input _ hi'
    have hc := C.mem_baseTriangles.mpr
      ⟨H.1, _, b, _, ⟨_, hi', hm, hb'⟩, hl, rfl⟩
    rw [hb] at hc
    exact notMem_empty _ hc
  have hh : l = t := A.iff.mp ⟨hx rfl, d, mem_sdiff.mpr ⟨(mem_sdiff.mp hd).1, hm⟩, H.1⟩
  subst l
  obtain rfl := partner_of_same_red H.1 ht
  exact ha

theorem one_short (K : C.BlockKit) (coin : Bool) (σ : C.B → Fin 3) (c : V → Bool)
    (H : C.Incidence S T e k) (hn : ¬ K.secured coin σ c T)
    (h : IsFeasible (triangles G) F) (hs : {S} ∈ F) (A : C.OneBasic e r)
    (ht : {e, p, r} ∈ triangles G) (hb : C.fullTriangles e = C.basicTriangles e) :
    act e p c ∧ r ∈ T := by
  obtain ⟨d, hd, l, rfl, _, ha, hu, _⟩ := uncovered K coin σ c H hn h
  rw [hb] at hu
  obtain ⟨rfl, rfl⟩ := sole_presentation h hs H.2.2.1 A ht hd hu
  exact ⟨ha, by simp⟩

end
end Tuza.Requests

namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {e f g r t k : Sym2 V} {S T : Finset (Sym2 V)}
  (X : C.RegularIndex) {i : Fin (singleCount F)}

theorem class_I (h : IsOptimal (triangles G) F)
    (A : C.TripleOne (X.entry i) e f g r t)
    (hf : C.fullTriangles f = C.basicTriangles f)
    (hg : C.fullTriangles g = C.basicTriangles g)
    (ht : T ∈ C.basicTriangles f) (hn : ¬ SinglePartner F (X.entry i) T) :
    X.CanPay {i} 86 := by
  obtain ⟨_, p, hp, h₁⟩ := A.first.basic
  obtain ⟨_, q, hq, h₂⟩ := A.second.basic
  obtain ⟨_, d, hd, h₃⟩ := A.mid.basic
  have hne : ({f, p, r} : Finset _) ≠ {g, q, r} := by
    intro heq
    have hf' := C.tagged_partner_out h.feasible A.single A.left h₁
      (a := r) (.inl ⟨A.first.basic.1, rfl⟩)
    have hm : g ∈ ({f, p, r} : Finset _) := by rw [heq]; simp
    rw [mem_insert, mem_insert, mem_singleton] at hm
    rcases hm.resolve_left A.fg.symm with rfl|rfl
    · exact hf' A.right
    exact A.first.basic.1 (mem_union_left _ (IsFeasible.single_sub A.single A.right))
  let B : Purchase Unit V := fun b s c => longI Unit e d b s c ∪ twoRed Unit f p g q r b s c
  apply (X.pay_from_draw _ B ?_).weaken
  · have hb := bill_union (longI Unit e d) (twoRed Unit f p g q r)
    rw [longI_bill Unit h₃] at hb
    have hB : Tuza.Requests.bill B ≤ 86 := by
      unfold B
      linarith only [hb, two_cost h₁ h₂ hne Unit]
    exact_mod_cast hB
  intro K b σ s c j hj R m k H _ hc
  obtain rfl := mem_singleton.mp hj
  have heq : X.entry j = {e, f, g} := (eq_of_subset_of_card_le
    (insert_subset A.long (insert_subset A.left (singleton_subset_iff.mpr A.right)))
    (by rw [triangles_triple G _ ((h.feasible.valid _ A.single).subset (mem_singleton_self _)),
      card_insert_of_notMem (by simp [A.ef, A.eg]), card_pair A.fg])).symm
  have hm := H.2.2.1
  rw [heq, mem_insert, mem_insert, mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact (longI_hit K b σ c H hc h.feasible A.mid h₃ (A.no_long_base h ht hn) Unit s).left
  · obtain ⟨ha, hr⟩ := one_short K b σ c H hc h.feasible A.single A.first h₁ hf
    exact ⟨r, mem_union_right _ (mem_buy (.inl ha)), hr⟩
  obtain ⟨ha, hr⟩ := one_short K b σ c H hc h.feasible A.single A.second h₂ hg
  exact ⟨r, mem_union_right _ (mem_buy (.inr ha)), hr⟩

end
end Tuza.ColorPlan.RegularIndex
