import Tuza.FanTurn
import Tuza.FullExtra

/-! # Exterior triangles through a reconfigured base (§10.1) -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P Q : PageGroup (Sym2 V)} {S T : Finset (Sym2 V)}
    {a x y u v w z : V} {e f r g : Sym2 V}

namespace ColorPlan
structure Switch (C : ColorPlan G F) (S : Finset (Sym2 V)) (P : PageGroup (Sym2 V))
    (e r : Sym2 V) : Prop where
  single : {S} ∈ F
  book : P ∈ books (F \ C.B)
  turn : FanTurn G S P e r
  outer : r ∉ extended G F

namespace Switch
variable (L : C.Switch S P e r) (h : IsOptimal (triangles G) F)
include L

theorem reconfigure (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hback : occupied H ⊆ extended G F) :
    ∃ A, Turned G H A S P e r :=
  L.turn.apply ho (hsub (C.single_ordinary L.single)) (hsub (mem_filter.mp L.book).1)
    (fun hm => L.outer (hback hm))

theorem old : e ∈ occupied (F \ C.B) :=
  support_subset_occupied (mem_filter.mp L.book).1 (fixed_subset _ L.turn.old)

include h

theorem other (ht : T ∈ triangles G) (ht' : T = {e,f,g})
    (hout : f ∉ extended G F) (hn : r ∉ T) : g ∈ bases (F \ C.B) := by
  obtain ⟨H,ho,hsub,hback,hfree⟩ := C.expose_sparse h (R := {g})
    (fun _ _ => (card_le_card inter_subset_left).trans (card_singleton _).le)
  obtain ⟨A,D⟩ := L.reconfigure ho hsub hback
  have he (x) (hx : x ∈ T) (ha : x ∈ occupied A) : x = g ∧ x ∈ occupied H := by
    have hh := (mem_insert.mp (D.support ha)).resolve_left (fun he => hn (he ▸ hx))
    rw [ht',mem_insert,mem_insert,mem_singleton] at hx
    exact ⟨(hx.resolve_left (fun he => D.free (he ▸ ha))).resolve_left
      (fun he => hout (he ▸ hback hh)),hh⟩
  obtain ⟨x,hx,ha⟩ := D.optimal.occupied_cover (triangles_triple G) _ ht
  obtain ⟨rfl,hxH⟩ := he _ hx ha
  have hxO : x ∈ occupied (F \ C.B) := by_contra fun hh => hfree _ (by simp) hh hxH
  have hEq : T ∩ occupied A = {x} := eq_singleton_iff_unique_mem.mpr
    ⟨mem_inter.mpr ⟨hx,ha⟩,fun y hy => (he y (mem_inter.mp hy).1 (mem_inter.mp hy).2).1⟩
  obtain ⟨j,k,hjk,hne,hi⟩ := D.optimal.only_base (triangles_triple G) ht hEq
  have hxb : x ∈ insert r (bases H) := D.bases_sub (mem_biUnion.mpr
    ⟨_,mem_filter.mpr ⟨hjk,card_pair hne⟩,by rw [fixed_pair,hi]; simp⟩)
  obtain ⟨I,hI,hxi⟩ := mem_biUnion.mp ((mem_insert.mp hxb).resolve_left
    (fun heq => hn (heq ▸ hx)))
  obtain ⟨J,hJ,hxj⟩ := mem_biUnion.mp hxO
  obtain rfl := ho.feasible.owner (mem_filter.mp hI).1 (hsub hJ) (fixed_subset _ hxi) hxj
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hJ,(mem_filter.mp hI).2⟩,hxi⟩

theorem second_switch {U : Finset (Sym2 V)} {t : Sym2 V} (M : C.Switch U Q g t)
    (ht : T ∈ triangles G) (ht' : T = {e,f,g}) (hout : f ∉ extended G F)
    (hr : r ∉ T) (htm : t ∉ T) (hst : S ≠ U) (hrt : r ≠ t) : False := by
  have hne : P ≠ Q := by
    rintro rfl
    have hc := (h.feasible.valid _ (mem_sdiff.mp (mem_filter.mp L.book).1).1).fixed_card
      (triangles_triple G)
    rw [ite_eq_left L.turn.size] at hc
    have heq := card_le_one.mp (by omega : (fixedEdges P).card ≤ 1) _ L.turn.old _ M.turn.old
    have hn := triangles_triple G _ ht
    rw [ht',heq,insert_comm] at hn
    rw [insert_eq_of_mem (mem_singleton_self g)] at hn
    have : ({f,g} : Finset _).card ≤ 2 := card_le_two
    omega
  obtain ⟨A,D⟩ := L.turn.apply h L.single (mem_sdiff.mp (mem_filter.mp L.book).1).1
    (fun hm => L.outer (mem_union_left _ hm))
  have hs : {U} ∈ A := D.keeps _ M.single
    (fun he => by have := L.turn.size; rw [← he,card_singleton] at this; omega)
    (by simpa using hst.symm)
  have hq : Q ∈ A := D.keeps _ (mem_sdiff.mp (mem_filter.mp M.book).1).1 hne.symm
    (fun he => by have := M.turn.size; rw [he,card_singleton] at this; omega)
  obtain ⟨B,B'⟩ := M.turn.apply D.optimal hs hq (fun hm =>
    M.outer (mem_union_left _ ((mem_insert.mp (D.support hm)).resolve_left hrt.symm)))
  obtain ⟨x,hx,hB⟩ := B'.optimal.occupied_cover (triangles_triple G) _ ht
  have hA := (mem_insert.mp (B'.support hB)).resolve_left (fun he => htm (he ▸ hx))
  have hF := (mem_insert.mp (D.support hA)).resolve_left (fun he => hr (he ▸ hx))
  rw [ht',mem_insert,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact D.free hA
  · exact hout (mem_union_left _ hF)
  exact B'.free hB

end Switch
end ColorPlan
end Tuza
