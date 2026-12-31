import Tuza.Late21Geometry

/-! # The individual part of a G/Z group (§21)

At a G with a second long contact the ticket is registered with the
actual base, orientation, second tip and parity of the graph. It is
absent on the exact exception in §18, where the old long contact
forces the purchase of the red edge of the short addition.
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

/-- A long correction and its contribution to the mixed register.
Purchases of the paired red are left to the common account. -/
def LongAccount (C : ColorPlan G F) (S : Edges V) (e r : Sym2 V) (price : ℚ) : Prop :=
  ∃ (P : C.TicketSite S) (Y : C.MarkBuy),
    (∀ j, (P.request j).role = .late ∧ (P.request j).paired = false) ∧
    (∀ σ, Cut.Reads 8 (Y true σ)) ∧ markBill (C := C) Y + P.fee ≤ price ∧
    ∀ (K : C.BlockKit) b σ c (D : Finset V) wide T f k, C.Incidence S T f k →
      ¬ K.secured b σ c T → e.toFinset ⊆ D → Disjoint T (Cut.redPayment r D wide c) →
      Disjoint T (Y b σ c) → P.Due T b c

theorem fixed_cost (Y : Requests.Purchase Unit V)
    (hy : ∀ b s c, Y b s c = Y b (fun _ => 0) c) :
    markBill (C := C) (fun b _ => Y b (fun _ => 0)) = Requests.bill Y := by
  unfold Requests.bill Requests.price
  rw [Requests.branches (fun b => 𝔼 s, 𝔼 c, ((Y b s c).card : ℚ))]
  have hh (b : Bool) : (𝔼 s, 𝔼 c, ((Y b s c).card : ℚ)) =
      𝔼 c, ((Y b (fun _ => 0) c).card : ℚ) := by
    rw [← Fintype.expect_const (ι := Requests.Draw Unit)
        (𝔼 c, ((Y b (fun _ => 0) c).card : ℚ))]
    exact expect_congr rfl (fun s _ => expect_congr rfl (fun c _ => by rw [hy b s c]))
  simp only [markBill,hh,Fintype.expect_const]

theorem LongAccount.mono {j k : ℚ} (H : LongAccount C S e r j) (hm : j ≤ k) :
    LongAccount C S e r k := by
  obtain ⟨P,Y,hP,hY,hc,hp⟩ := H
  exact ⟨P,Y,hP,hY,hc.trans hm,hp⟩

end LatePair
namespace Growing21
open LatePair
variable (A : C.Growing21 a x y u v)
include h A

theorem no_ticket (hn : C.baseTriangles s(x,y) = ∅) :
    LongAccount C (tri a x y) s(x,y) s(a,u) (87/2) := by
  let Y := twoRed Unit s(x,y) s(y,v) s(a,x) s(a,v) s(x,v)
  have hne : ({s(x,y),s(y,v),s(x,v)} : Edges V) ≠ {s(a,x),s(a,v),s(x,v)} := by
    intro he
    have hh : s(a,x) ∈ ({s(x,y),s(y,v),s(x,v)} : Edges V) := by rw [he]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hh
    rcases hh.resolve_left A.one.ef.symm with ht|ht
    · exact C.tagged_partner_out h.feasible A.one.single A.one.long A.join.longTri
        (a := s(x,v)) (.inl ⟨A.one.mid.basic.1,rfl⟩) (ht ▸ A.one.left)
    exact A.one.mid.basic.1 (mem_union_left _ (IsFeasible.single_sub A.one.single (ht ▸ A.one.left)))
  refine ⟨TicketSite.nil C A.one.single,fun b _ => Y b (fun _ => 0),
    fun j => False.elim (notMem_empty _ j.property),fun _ => Requests.twoRed_local _ _ _ _ _ _ _,?_,?_⟩
  · rw [fixed_cost Y (by intros; rfl),TicketSite.nil_fee]
    unfold Y
    linarith only [Requests.two_cost A.join.longTri (A.added_tri h.feasible) hne Unit]
  intro K b σ c D wide T f k I hu ha hm hd
  rcases A.fallback h I hu ha wide hm with ⟨rfl,hc⟩|⟨rfl,hc⟩|ht
  · exact (disjoint_left.mp hd (by simp : s(x,v) ∈ _) (mem_buy (.inr hc))).elim
  · exact (disjoint_left.mp hd (by simp : s(x,v) ∈ _) (mem_buy (.inl hc))).elim
  exact (notMem_empty _ (hn ▸ ht)).elim

theorem no_spoke (ht : T ∈ C.baseTriangles s(x,y)) : ¬C.HasBasicSpoke s(a,x) := by
  obtain ⟨_,J⟩ := base_triangles_nonempty ⟨_,ht⟩
  exact OnlySingles.free h.feasible A.one.single A.one.left (fun _ hw => A.one.first_single h J hw)

theorem ticket_discharge {d : Sym2 V} {side : Bool} (R : C.MixedRow a v x y w side)
    (hf : ¬C.HasBasicSpoke s(a,x)) (hr : tri x y w = {s(x,y),q,k})
    (_hq : C.Calls q d) (hk : C.Red k)
    (ha : act s(a,x) s(a,v) c) (marked : Bool)
    (hd : Disjoint ({s(a,x),s(a,v),s(x,v)} : Edges V)
      (Gpayment Unit s(x,y) s(y,v) q s(x,v) marked b (fun _ => 0) c)) :
    (Nomination.growth R hf).required b c := by
  let N := Nomination.growth R hf
  have hn : N.active c := ha
  refine ⟨hn,show ¬N.lateException c from ?_⟩
  intro he
  obtain ⟨hl,g,_,hg,⟨d',hg'⟩,hnq⟩ := N.exception h.feasible rfl hn he
  change g ∈ tri x y w at hg
  rw [hr,mem_insert,mem_insert,mem_singleton] at hg
  have heq : g = q := by
    rcases hg with h₁|h₁|h₁
    · subst g
      obtain ⟨i,hi,hm,_⟩ := hg'
      exact ((mem_sdiff.mp (C.single_nonbase h.feasible A.one.single A.one.long)).2
        (mem_biUnion.mpr ⟨i,C.ordinary hi,hm⟩)).elim
    · exact h₁
    subst g
    exact (C.red_out h.feasible hk (mem_sdiff.mp (hg'.blue h.feasible)).1).elim
  subst g
  have hy : act s(x,y) s(y,v) c := hl
  have hn' : ¬Gsecond q s(x,y) marked b c := fun hh => hnq hh.2
  exact disjoint_left.mp hd (by simp : s(x,v) ∈ _) (by simp [Gpayment,hn',hy])

include hi
theorem with_ticket (ht : T ∈ C.baseTriangles s(x,y)) :
    LongAccount C (tri a x y) s(x,y) s(a,u) (115/2) := by
  obtain ⟨w,side,rfl,R⟩ := A.join.row h.feasible ht
  obtain ⟨ht',q,d,k,hq,hk,hr⟩ := C.mem_baseTriangles.mp ht
  let N := Nomination.growth R (A.no_spoke h ht)
  have hq' : {s(x,y),q,k} ∈ triangles G := hr ▸ ht'
  have hm : C.Trial s(x,y) q := ⟨hq.blue h.feasible,k,hk,hq'⟩
  let m := decide (k ∈ C.marks)
  let Y := Gpayment Unit s(x,y) s(y,v) q s(x,v) m
  have hl := C.nonbase_blue A.join.longEdge
  have hN : N.demand ∈ tri a x y := A.one.left
  refine ⟨TicketSite.lone A.one.single N hN,fun b _ => Y b (fun _ => 0),
    fun _ => ⟨rfl,rfl⟩,fun _ => Requests.Gpayment_local _ _ _ _ _ _ _,?_,?_⟩
  · rw [fixed_cost Y (by intros; rfl),TicketSite.lone_fee A.one.single N hN]
    change Requests.bill Y + 14 ≤ _
    have hp := Requests.Gcost Unit h.feasible A.join.longTri hl (.inl A.one.mid.basic.1) hm m
    unfold Y
    split at hp <;> linarith only [hp]
  intro K b σ c D wide U f l I hu ha hb hd
  have H := Requests.Gprotect (p := s(y,v)) (t := s(x,v)) h.feasible K σ hq' m
    (fun h => of_decide_eq_true h) b (fun _ : Unit => 0) c
  have hmiss : ¬ Requests.Hits (K.buy b σ c ∪ Y b (fun _ => 0) c) U := by
    rintro ⟨e,he,he'⟩
    exact (mem_union.mp he).elim (fun h => hu ⟨e,he',.inr h⟩) (disjoint_left.mp hd he')
  rcases A.fallback h I hu ha wide hb with ⟨rfl,hc⟩|⟨rfl,hc⟩|htU
  · have hct : ({s(a,x),s(a,v),s(x,v)} : Edges V) = N.contact := by
      change _ = tri a v x
      rw [tri_swap_last,book_sides]
    rw [hct]
    exact TicketSite.lone_due _ _ _ (A.ticket_discharge h R (A.no_spoke h ht) hr hq hk hc m hd)
  · exact (hmiss (H.1 hc)).elim
  have he := (card_le_one.mp (A.one.long_limit h hi A.added) _ htU _ ht).trans hr
  rw [he] at hmiss hu
  exact (hmiss (H.2.1 (BlockKit.unpaid_act hu
      (C.single_edge_blue h.feasible A.one.single A.one.long) hm.blue))).elim

end Growing21
end
end Tuza.ColorPlan
