import Tuza.RegularBlocks

/-! # A balanced block split after earlier-neighbor tests

For an active mark yt at a crossing demand xy, force the other two
block vertices to the color of x. Neither can be a blue partner
through y. Thus every earlier-neighbor test involving either vertex
is consistent with the forced split.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Credits (bit halfPow)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {i : PageGroup (Sym2 V)} {e f : Sym2 V} {x y t p q : V}
    {A : Finset (Sym2 V)} (h : IsFeasible (triangles G) F)

def Balanced (C : ColorPlan G F) (i : PageGroup (Sym2 V)) (c : V → Bool) :=
  (Cut.select G c (C.zone i) true).card = 2

structure Complement (C : ColorPlan G F) (i : PageGroup (Sym2 V)) (y t p q : V) : Prop where
  block : i ∈ C.B
  mark : s(y,t) ∈ C.zone i
  other : s(p,q) ∈ C.zone i
  separate : Apart s(y,t) s(p,q)
  all : ∀ v, OnGroup i v → v = y ∨ v = t ∨ v = p ∨ v = q

include h

theorem complement (hi : i ∈ C.B) (he : s(y,t) ∈ C.zone i) :
    ∃ p q, C.Complement i y t p q := by
  obtain ⟨hiF,hc⟩ := mem_filter.mp (C.sub hi)
  have hv := h.valid _ hiF
  have hh : ∃ W : Finset V, W.card = 4 ∧ ∀ v, v ∈ W ↔ OnGroup i v := by
    obtain ⟨a,b,c,d,rfl,hcd,_⟩ := hv.shape hc
    have ⟨hab,hbc,hca⟩ := tri_distinct (hv.subset (by simp : tri a b c ∈ _))
    have ⟨_,hbd,hda⟩ := tri_distinct (hv.subset (by simp : tri a b d ∈ _))
    exact ⟨{a,b,c,d},by simp [hab,hbc,hca.symm,hbd,hda.symm,hcd],fun _ => by simp [on_pair]⟩
  obtain ⟨W,hw,hW⟩ := hh
  have hyt : y ≠ t := (show G.Adj y t from C.zone_edge h hiF he).ne
  have hs : {y,t} ⊆ W := insert_subset ((hW _).mpr (zone_on he (by simp)))
    (singleton_subset_iff.mpr ((hW _).mpr (zone_on he (by simp))))
  have h2 : (W \ {y,t}).card = 2 := by rw [card_sdiff_of_subset hs,hw,card_pair hyt]
  obtain ⟨p,q,hpq,heq⟩ := card_eq_two.mp h2
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp (show p ∈ W \ {y,t} by rw [heq]; simp)
  obtain ⟨hq,hq'⟩ := mem_sdiff.mp (show q ∈ W \ {y,t} by rw [heq]; simp)
  refine ⟨p,q,hi,he,?_,?_,?_⟩
  · rw [zone,ite_eq_left hi]
    exact hv.block_pair hc (C.closes _ hi).1 ((hW _).mp hp) ((hW _).mp hq) hpq
  · intro v hv hu
    rcases Sym2.mem_iff.mp hu with rfl|rfl
    · exact hp' (by simpa using hv)
    exact hq' (by simpa using hv)
  intro v hv
  have hm := (hW v).mpr hv
  by_cases ha : v ∈ ({y,t} : Finset V)
  · simp only [mem_insert,mem_singleton] at ha
    tauto
  have hb := mem_sdiff.mpr ⟨hm,ha⟩
  rw [heq,mem_insert,mem_singleton] at hb
  tauto

namespace Complement
variable (D : C.Complement i y t p q)
include D

theorem balanced {c : V → Bool} {b : Bool} (hy : c y = !b) (ht : c t = !b)
    (hp : c p = b) (hq : c q = b) : C.Balanced i c := by
  have hi := (mem_filter.mp (C.sub D.block)).1
  have hn : s(y,t) ≠ s(p,q) :=
    fun he => D.separate y (by simp) (by rw [← he]; simp)
  have hs : Cut.select G c (C.zone i) true = {s(y,t),s(p,q)} := by
    refine Subset.antisymm ?_ (insert_subset
      (FullCut.paid_mem (C.zone_edge h hi D.mark) D.mark (by simp [hy,ht]))
      (singleton_subset_iff.mpr
        (FullCut.paid_mem (C.zone_edge h hi D.other) D.other (by simp [hp,hq]))))
    intro e he
    obtain ⟨he,hs⟩ := mem_filter.mp he
    obtain ⟨he,hg⟩ := Cut.mem_prune.mp he
    induction e using Sym2.ind with | h u v =>
    have hu := D.all u (zone_on he (by simp))
    have hv := D.all v (zone_on he (by simp))
    have hne := (show G.Adj u v from hg).ne
    have hc : c u = c v := by simpa using hs
    have hbb : b ≠ !b := by cases b <;> decide
    simp only [mem_insert,mem_singleton,Sym2.eq_iff]
    grind only
  rw [Balanced,hs,card_pair hn]

theorem off_side (H : C.Tests s(x,y) A) {v : V} (hv : v ∈ s(p,q)) :
    v ∉ insert t (insert y (side y A)) := by
  have hn : v ∉ s(y,t) := fun hh => D.separate v hh hv
  have hvy : y ≠ v := by rintro rfl; simp at hn
  intro hm
  rw [mem_insert,mem_insert,mem_side] at hm
  rcases hm with rfl|rfl|hm
  · simp at hn
  · simp at hn
  have hi := D.block
  obtain ⟨hiF,hc⟩ := mem_filter.mp (C.sub hi)
  have hy := (h.valid _ hiF).block_pair hc (C.closes _ hi).1
    (zone_on D.mark (by simp : y ∈ _)) (zone_on D.other hv) hvy
  exact disjoint_left.mp (C.block_disjoint_ordinary h hi) (mem_sdiff.mp (H _ hm).blue).1 hy

theorem chance (H : C.Tests s(x,y) A) (hn : x ≠ y) (hxt : x ≠ t) (ht : s(x,t) ∉ A) :
    halfPow (A.card + 4) ≤ 𝔼 c : V → Bool,
      bit (Pass s(x,y) A c ∧ Cut.same c s(x,t) = false ∧ C.Balanced i c) := by
  let L := insert p (insert q (insert x (side x A)))
  let R := insert t (insert y (side y A))
  have hd : Disjoint L R := by
    unfold L R
    rw [disjoint_insert_left,disjoint_insert_left,disjoint_insert_right]
    exact ⟨D.off_side h H (by simp),D.off_side h H (by simp),by simp [hxt.symm,ht],H.separate h hn⟩
  have hc : L.card + R.card ≤ A.card + 4 + 1 := by
    have := H.count
    have hL : L.card ≤ (side x A).card + 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))))
    have hR : R.card ≤ (side y A).card + 2 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))
    omega
  refine Credits.Colors.align_bound (insert_nonempty _ _) hd hc ?_
  rintro c ⟨b,hl,hr⟩
  have hx := hl x (by simp)
  have ht := hr t (by simp [R])
  exact ⟨H.pass c (b := b) (fun _ hh => hl _ (mem_insert_of_mem (mem_insert_of_mem hh)))
    (fun _ hh => hr _ (mem_insert_of_mem hh)),by simp [hx,ht],
    D.balanced h (hr y (by simp [R])) ht (hl p (by simp)) (hl q (by simp))⟩

end Complement
end
end Tuza.ColorPlan
