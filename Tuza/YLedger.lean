import Tuza.ZPayment
import Tuza.RemainingSites

/-! # Simultaneous Y payments with a prescribed set of incoming requests (§14)
All requests use the actual partner edge as the index of a test. -/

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


def AtY (C : ColorPlan G F) (S : Finset (Sym2 V)) (f : Sym2 V) : Prop :=
  ∃ o x y u i j, S = tri o x y ∧ f = s(x,y) ∧ C.FanLengths o x y u ∧
    C.SpokeFan o x y u i j ∧ i ≠ j

theorem AtY.faces (A : C.AtY S f) : C.FacesY f := by
  obtain ⟨_,_,_,_,_,_,_,he,_,B,hn⟩ := A
  exact ⟨_,_,_,_,_,_,B,hn,he⟩

include h in
theorem AtY.no_common (A : C.AtY S f) (J : C.PriorityJoin S T f g t) (B : C.FacesY g) : False := by
  obtain ⟨_,_,_,_,_,_,_,rfl,_,W,_⟩ := A
  obtain ⟨_,_,_,_,_,_,Z,_,rfl⟩ := B
  exact W.no_common Z h J.outer J.contact

include h hinj in
theorem AtY.restrictions (A : C.AtY S f) (J : C.PriorityJoin S T f g t) :
    ¬ C.Dispensable T {f,g,t} ∧ ¬ C.FanPriority T g ∧
    (∀ e ∈ T, e ≠ g → (C.baseTriangles e).card ≤ 1 ∧
      (∀ k, C.BaseKey e k → k = t) ∧
      ∀ p r, C.OrdinarySpoke p → r ∉ extended G F → {e,p,r} ∈ triangles G → r = t) ∧
    (∀ e a r i, C.ShortSpoke T g e a r i → {f,g,t} ∈ C.longObligations g r) := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl,L,W,hn⟩ := A
  have H := W.through J
  refine ⟨W.no_guard h L hinj J,fun hp => H.no_priority h hn hp,?_,
    fun _ _ _ _ B => (H.long_obligation h hn B).2⟩
  intro e he heg
  refine ⟨?_,fun _ => H.priority_base h hn he heg,fun _ _ => H.priority_spoke h hn he heg⟩
  by_contra! hh
  exact H.no_two_off h hn he heg (C.two_base h J.right he hh)

namespace RegularIndex
variable (X : C.RegularIndex)
    (P : X.Plans) (K : C.BlockKit)
    (M : Finset (Finset (Sym2 V))) (long : Finset (Sym2 V) → Sym2 V)
    (incoming : Finset (Sym2 V) → Finset (Sym2 V))
include h hinj

theorem fan_choices {n : Fin (singleCount F)} (hn : n ∈ X.needsWork) :
    C.WeakCase (X.entry n) ∨
    (∃ f, C.AtY (X.entry n) f) ∨
    (∃ o x y u, X.entry n = tri o x y ∧ C.ClassZ o x y u) := by
  rcases X.remaining_classes h hinj hn with H|⟨o,x,y,u,he,A,B⟩
  · exact .inl H
  rcases B with ⟨i,j,W,hij⟩|⟨hx,hy⟩
  · exact .inr (.inl ⟨_,o,x,y,u,i,j,he,rfl,A.lengths,W,hij⟩)
  exact .inr (.inr ⟨_,_,_,_,he,A,hx,hy⟩)

/-- Every contact for which a partner has been charged is protected.
Every other miss is an exterior single partner, with an actual order at
the regular endpoint if present. -/
theorem pay_Y (cap : Bool)
    (hm : ∀ S ∈ M, C.AtY S (long S))
    (ht : ∀ S ∈ M, ∀ f ∈ incoming S, ∃ U t, C.PriorityJoin S U (long S) f t) :
    ∃ (Y : C.MarkBuy) (Q : X.Orders),
      (markBill (C := C) Y : ℝ) + X.totalOrders P Q ≤
        (169/2) * M.card + 9 * (∑ S ∈ M, (incoming S).card : ℕ) ∧
      ∀ coin σ c, ∀ S ∈ M, ∀ T e k, C.Incidence S T e k → ¬K.secured coin σ c T →
        Disjoint T (Y coin σ c) →
        e = long S ∧ coin = true ∧
          (∃ U g t, C.PriorityJoin S U e g t ∧ T = {e,g,t} ∧ g ∉ incoming S) ∧
          ∀ z g t, C.PriorityJoin S (X.single z) e g t → ∀ w, e ∈ (Q w z g).active coin := by
  have loc (S : M) : ∃ (Y : C.MarkBuy) (Q : X.Orders),
      (markBill (C := C) Y : ℝ) + X.totalOrders P Q ≤ 169/2 + 9 * (incoming S.val).card ∧
      ∀ coin σ c T e k, C.Incidence S.val T e k → ¬K.secured coin σ c T →
        Disjoint T (Y coin σ c) →
        e = long S.val ∧ coin = true ∧
          (∃ U g t, C.PriorityJoin S.val U e g t ∧ T = {e,g,t} ∧ g ∉ incoming S.val) ∧
          ∀ z g t, C.PriorityJoin S.val (X.single z) e g t → ∀ w, e ∈ (Q w z g).active coin := by
    obtain ⟨o,x,y,u,i,j,he,hl,L,B,hij⟩ := hm _ S.property
    have hd : C.Tests (long S.val) (incoming S.val) := by
      intro f hf
      obtain ⟨_,_,J⟩ := ht _ S.property f hf
      exact ⟨C.single_edge_blue h.feasible J.right J.second,_,.inl J.outer,J.contact⟩
    rw [hl] at hd
    have H := B.payment_Y h hinj L X P hij K hd cap
    rw [← he,← hl] at H
    exact H
  choose Y Q H using loc
  refine ⟨MarkBuy.pack Y,X.combineOrders Q,?_,?_⟩
  · have hs := sum_le_sum (s := univ) fun S _ => (H S).1
    rw [sum_add_distrib] at hs
    refine (add_le_add (Rat.cast_le.mpr (MarkBuy.pack_bound Y)) (X.combineOrders_price P Q)).trans ?_
    rw [Rat.cast_sum]
    refine hs.trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum]
    simp only [card_univ,Fintype.card_coe]
    change _ + _ * ((∑ S ∈ M.attach, (incoming S.val).card : ℕ) : ℝ) ≤ _
    rw [sum_attach _ (fun S => (incoming S).card),mul_comm (169/2 : ℝ)]
  intro coin σ c S hS T e k hi hu hd
  let n : M := ⟨S,hS⟩
  have hs : Y n coin σ c ⊆ MarkBuy.pack Y coin σ c :=
    subset_biUnion_of_mem (fun i => Y i coin σ c) (mem_univ n)
  obtain ⟨he,hb,hg,hq⟩ := (H n).2 coin σ c T e k hi hu (hd.mono_right hs)
  exact ⟨he,hb,hg,fun z g t J w => X.combineOrders_sub Q n w z g coin (hq z g t J w)⟩

end RegularIndex
end
end Tuza.ColorPlan
