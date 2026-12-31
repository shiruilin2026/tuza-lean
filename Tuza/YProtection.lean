import Tuza.YPayment

/-! # Actual coverage at Y
An unpaid incidence targets an unrequested single on heads. If the site
opposite is regular, the corresponding head order has been placed. -/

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

variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool} {coin cap : Bool}

include h in
theorem FanLengths.contact_cases (L : C.FanLengths o x y u) (hs : {tri o x y} ∈ F)
    (H : C.Incidence (tri o x y) T e k) :
    (e = s(o,x) ∧ T = {s(o,x),s(x,u),s(o,u)}) ∨ e = s(x,y) ∨
    (e = s(o,y) ∧ T = {s(o,y),s(y,u),s(o,u)}) := by
  have hm := H.2.2.1
  rw [tri,mem_insert,mem_insert,mem_singleton,eq_swap (a := y) (b := o)] at hm
  obtain ⟨hl,hr⟩ := paired_full h hs ((L.first_tip u).mpr rfl) ((L.second_tip u).mpr rfl)
    (C.basic_tips_two (by have := L.long; omega))
  have ht : T ∈ C.fullTriangles e := by
    obtain ⟨ht,_,_,_,p,hp,r,hr,_,he⟩ := H
    exact C.mem_fullTriangles.mpr ⟨ht,p,hp,r,hr,he⟩
  rcases hm with rfl|rfl|rfl
  · rw [hl] at ht
    exact .inl ⟨rfl,(short_unique L.first ht).trans (tri_edges _ _ _)⟩
  · exact .inr (.inl rfl)
  rw [hr] at ht
  exact .inr (.inr ⟨rfl,(short_unique L.second ht).trans (tri_edges _ _ _)⟩)

theorem BlockKit.unpaid_act (hu : ¬K.secured coin σ c {e,f,r})
    (he : e ∈ C.blue) (hf : f ∈ C.blue) : act e f c :=
  ⟨Bool.eq_false_iff.mpr fun hh => hu ⟨e,by simp,.inl ⟨he,hh⟩⟩,
    Bool.eq_false_iff.mpr fun hh => hu ⟨f,by simp,.inl ⟨hf,hh⟩⟩⟩

namespace SpokeFan
variable (A : C.SpokeFan o x y u i j) (L : C.FanLengths o x y u)
    (X : C.RegularIndex) (P : X.Plans)
include A h L

theorem missed_Y (H : C.Incidence (tri o x y) T e k) (hu : ¬K.secured coin σ c T)
    (hd : Disjoint T (buyY o x y u cap R coin c)) :
    e = s(x,y) ∧ coin = true ∧ ∃ U g t,
      C.PriorityJoin (tri o x y) U s(x,y) g t ∧ T = {s(x,y),g,t} ∧ g ∉ R := by
  have he : e = s(x,y) := by
    rcases L.contact_cases h A.single H with ⟨rfl,rfl⟩|he|⟨rfl,rfl⟩
    · have ha := BlockKit.unpaid_act hu H.2.2.2.1 A.spoke.blue
      exact False.elim (disjoint_left.mp hd (by simp : s(o,u) ∈ _)
        (mem_union_left _ (by simp [pairedRed,ha])))
    · exact he
    have ha := BlockKit.unpaid_act hu H.2.2.2.1 A.flip.spoke.blue
    exact False.elim (disjoint_left.mp hd (by simp : s(o,u) ∈ _)
      (mem_union_left _ (by simp [pairedRed,ha])))
  subst e
  have hc : crossing s(x,y) c := (H.unpaid hu).1
  have hm : s(x,y) ∈ T := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := H; simp
  have hb : coin = true := by
    cases coin
    · exact False.elim (disjoint_left.mp hd hm (mem_union_right _ (yLong_tail cap hc)))
    exact rfl
  subst coin
  obtain ⟨U,g,t,J,rfl⟩ := A.single_on_long h (no_base_head h (A.no_base_long h) H hu)
  refine ⟨rfl,rfl,_,_,_,J,rfl,?_⟩
  have ha := BlockKit.unpaid_act hu H.2.2.2.1 (C.single_edge_blue h.feasible J.right J.second)
  exact fun hg => disjoint_left.mp hd hm (mem_union_right _ (yLong_head cap hg ha))

omit L in
theorem incoming_Y (J : C.PriorityJoin (tri o x y) T s(x,y) f t)
    (hf : f ∈ R) (hu : ¬K.secured coin σ c {s(x,y),f,t}) :
    s(x,y) ∈ buyY o x y u cap R coin c := by
  have ha := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible A.single J.first)
    (C.single_edge_blue h.feasible J.right J.second)
  apply mem_union_right
  cases coin
  · exact yLong_tail cap ha.1
  exact yLong_head cap hf ha

include hinj

theorem regular_Y {z : X.sites} (H : C.Incidence (tri o x y) T e k)
    (hu : ¬K.secured coin σ c T) (hd : Disjoint T (buyY o x y u cap R coin c))
    (J : C.PriorityJoin (tri o x y) (X.single z) e f t)
    (w : X.sites → Bool) (π : Equiv.Perm (Sym2 V)) :
    ¬Disjoint {e,f,t} (X.protectedEdges K (X.headOrders (tri o x y) s(x,y)
      (X.outerNeighbors (tri o x y) s(x,y)) h.feasible) w coin π c σ) := by
  obtain ⟨rfl,rfl,_⟩ := A.missed_Y h L H hu hd
  exact X.headOrders_hit h hinj _ _ _ h.feasible K (mem_filter.mpr ⟨mem_univ _,_,_,J⟩)
    (J.common h.feasible) w π c σ

theorem payment_Y (hne : i ≠ j) (K : C.BlockKit) (D : C.Tests s(x,y) R) (cap : Bool) :
    ∃ (Y : C.MarkBuy) (Q : X.Orders),
      (markBill (C := C) Y : ℝ) + X.totalOrders P Q ≤ 169/2 + 9 * R.card ∧
      ∀ coin σ c T e k, C.Incidence (tri o x y) T e k → ¬K.secured coin σ c T →
        Disjoint T (Y coin σ c) →
        e = s(x,y) ∧ coin = true ∧
        (∃ U g t, C.PriorityJoin (tri o x y) U e g t ∧ T = {e,g,t} ∧ g ∉ R) ∧
        ∀ z g t, C.PriorityJoin (tri o x y) (X.single z) e g t →
          ∀ w, e ∈ (Q w z g).active coin := by
  refine ⟨fun coin _ => buyY o x y u cap R coin,X.headOrders (tri o x y) s(x,y)
    (X.outerNeighbors (tri o x y) s(x,y)) h.feasible,?_,?_⟩
  · have hp := A.ledger_Y h hinj hne X P D cap
    norm_num [routine] at hp
    exact hp
  intro coin σ c T e k H hu hd
  obtain ⟨rfl,rfl,hU⟩ := A.missed_Y h L H hu hd
  refine ⟨rfl,rfl,hU,?_⟩
  intro z g t J w
  have hz : z ∈ X.outerNeighbors (tri o x y) s(x,y) :=
    mem_filter.mpr ⟨mem_univ _,_,_,J⟩
  rw [RegularIndex.headOrders,dite_eq_left ⟨hz,t,J.common h.feasible⟩]
  exact mem_union_right _ (mem_singleton_self _)

end SpokeFan
end
end Tuza.ColorPlan
