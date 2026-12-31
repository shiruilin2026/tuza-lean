import Tuza.DuoTight
import Tuza.MultiplePriority

/-! # Exact fees on the two old head contacts -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace ShortDuo
variable (A : C.ShortDuo S e f g r s) (K : C.BlockKit)
include A h

theorem dual_heads {b : ℚ} (hg : C.fullTriangles g = ∅)
    (E : C.OnlySingles S e) (J : C.OnlySingles S f)
    (P : C.Primary e p r) (Q : C.Primary f q s)
    (hb : 44 + ((C.exteriorBases e).card + ((C.exteriorBases f).card : ℚ)) * (27/4) + b ≤ 86) :
    K.DuoPlan S (bothRequests {e,p,r} {f,q,s}) b := by
  have L := (all_lights A.single A.left (E.free h.feasible A.single A.left)).union
    (all_lights A.single A.right (J.free h.feasible A.single A.right))
  rw [card_exteriorOptions A.single A.left,card_exteriorOptions A.single A.right] at L
  refine BlockKit.DuoPlan.lights (z := 0) h.feasible A.single (A.empty_tail h K hg).home_at L
    (fun _ => ∅) (.const _) (by simp) ?_ (by simpa using hb)
  intro σ c T t k I _ hn _
  have ht := I.2.2.1
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact (A.duo_old h.feasible I hn P).elim (fun he => .inr (.inl ⟨rfl,he⟩))
      (fun hh => .inl (mem_union_left _ hh))
  · exact (A.swap.duo_old h.feasible I hn Q).elim (fun he => .inr (.inr ⟨rfl,he⟩))
      (fun hh => .inl (mem_union_right _ hh))
  exact False.elim (notMem_empty _ (hg ▸ I.full))

end ShortDuo

namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

include h

theorem vacant_direct (A : C.ShortDuo (X.entry i) e f g r s) (hg : C.fullTriangles g = ∅)
    (hz : 72 * rate (1 + (C.exteriorBases e).card) +
      72 * rate (1 + (C.exteriorBases f).card) ≤ 54) :
    X.MarkClaim K P D L i 98 := by
  obtain ⟨Z,hZ,hz',hc⟩ := A.duo_head h.feasible
  obtain ⟨Y,hY,hy',hd⟩ := A.swap.duo_head h.feasible
  have hp (c : V → Bool) : ((Z c ∪ Y c).card : ℚ) ≤ (Z c).card + ((Y c).card : ℚ) := by
    exact_mod_cast card_union_le (Z c) (Y c)
  have hx := expect_le_expect (s := univ) fun c _ => hp c
  rw [expect_add_distrib] at hx
  obtain ⟨R,hR,hr⟩ := (A.empty_tail h K hg).home_at
  let M : C.MarkBuy := fun b σ c => if b then Z c ∪ Y c else R c σ
  refine ⟨TicketSite.nil C A.single,fun _ => X.noRequests,fun _ _ => M,?_,?_,
    fun j => False.elim (notMem_empty _ j.property)⟩
  · have hp' : markBill (C := C) M ≤ 98 := by
      simp only [M,markBill,↓reduceIte,Bool.false_eq_true,Fintype.expect_const]
      linarith only [hx,hz',hy',hz,hr]
    simpa only [Fintype.expect_const,X.no_orders P,TicketSite.nil_fee,zero_add,Rat.cast_zero,
      add_zero,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hp'
  intro w b σ c t' T t k I hd' hn hh
  cases b
  · exact False.elim (hR c σ T t k I hd' hn hh)
  change Disjoint T (Z c ∪ Y c) at hh
  have ht := I.2.2.1
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
  exfalso
  rcases ht with rfl|rfl|rfl
  · exact hc K σ c T k I hn (hh.mono_right subset_union_left)
  · exact hd K σ c T k I hn (hh.mono_right subset_union_right)
  exact notMem_empty _ (hg ▸ I.full)

end RegularIndex
end
end Tuza.ColorPlan
