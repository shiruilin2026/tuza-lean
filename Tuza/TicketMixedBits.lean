import Tuza.TicketMixedGraph

/-! # Saving the cost of a mixed ticket on both branches

One chosen class G user is excused on the simultaneous event.
Requiring inactivity of every other third vertex gives a lower
bound independent of any conditional test on those users.
-/
namespace Tuza.Tickets.Tests
open Finset
open Tuza.Credits (halfPow)
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] (D : Tests V)
    {a y w : V} {t : Bool} {S A R : Finset V}

def discount (a y w : V) (t : Bool) (c : V → Bool) :=
  D.cross c ∧ D.active a c ∧ ¬ spin D.b y (D.side a) c ∧ spin D.b w t c

def exclusive (R : Finset V) (a y w : V) (t : Bool) (c : V → Bool) :=
  D.discount a y w t c ∧ ∀ u ∈ R.erase a, ¬ D.active u c

def adjusted (S A : Finset V) (a y w : V) (t : Bool) (c : V → Bool) :=
  D.cross c ∧ ((∃ u ∈ S, D.need u c) ∨
    ∃ u ∈ A, D.active u c ∧ (u ≠ a ∨ ¬ D.discount a y w t c))

structure Ready (R : Finset V) (a y w : V) : Prop where
  main : a ∈ R
  left : D.b ∉ R
  right : D.x ∉ R
  yLeft : y ≠ D.b
  yRight : y ≠ D.x
  yOut : y ∉ R
  wLeft : w ≠ D.b
  wRight : w ≠ D.x
  wOut : w ∉ R
  diff : w ≠ y

theorem exclusive_mass (H : D.Ready R a y w) (t : Bool) :
    mass (D.exclusive R a y w t) = halfPow (R.card + 3) := by
  let u (p : V) := if p = a then D.side a else !D.side p
  let v (p : V) := if p = y then !D.side a else t
  have hd : Disjoint R {y,w} := by
    simp [disjoint_insert_right,H.yOut,H.wOut]
  have he : D.exclusive R a y w t = fun c =>
      D.prescribed R u c ∧ ∀ p ∈ ({y,w} : Finset _), spin D.b p (v p) c := by
    ext c
    simp only [exclusive,discount,active,prescribed,forall_mem_insert,mem_singleton,forall_eq,
      v,H.diff,↓reduceIte,neg_spin]
    constructor
    · rintro ⟨⟨hc,ha,hy,hw⟩,ho⟩
      refine ⟨⟨hc,fun p hp => ?_⟩,hy,hw⟩
      by_cases hn : p = a
      · subst p
        exact (by simpa [u] using ha)
      simpa [u,hn,neg_spin] using ho p (mem_erase.mpr ⟨hn,hp⟩)
    rintro ⟨⟨hc,hu⟩,hy,hw⟩
    refine ⟨⟨hc,by simpa [u] using hu _ H.main,hy,hw⟩,?_⟩
    intro p hp
    obtain ⟨hn,hp⟩ := mem_erase.mp hp
    simpa [u,hn,neg_spin] using hu p hp
  rw [he,D.combine u v H.left H.right (by simp [H.yLeft.symm,H.wLeft.symm])
    (by simp [H.yRight.symm,H.wRight.symm]) hd,card_pair H.diff.symm]

theorem payment_drop (H : D.Ready R a y w) (t : Bool)
    (hs : S ⊆ R) (ha : A ⊆ R) (hn : a ∉ S) (hm : a ∈ A) :
    mass (D.adjusted S A a y w t) ≤ mass (D.pay S A) - halfPow (R.card + 3) := by
  have hh := partition (D.pay S A) (D.exclusive R a y w t)
  have he : mass (fun c => D.pay S A c ∧ D.exclusive R a y w t c) ≥ halfPow (R.card + 3) := by
    rw [← D.exclusive_mass H]
    exact mass_le fun c hc => ⟨⟨hc.1.1,.inr ⟨a,hm,hc.1.2.1⟩⟩,hc⟩
  have hl : mass (D.adjusted S A a y w t) ≤
      mass (fun c => D.pay S A c ∧ ¬ D.exclusive R a y w t c) := by
    apply mass_le
    rintro c ⟨hc,Hc⟩
    rcases Hc with ⟨u,hu,hv⟩|⟨u,hu,hv,hh⟩
    · exact ⟨⟨hc,.inl ⟨u,hu,hv⟩⟩,fun hd =>
        hd.2 u (mem_erase.mpr ⟨ne_of_mem_of_not_mem hu hn,hs hu⟩) hv.1⟩
    exact ⟨⟨hc,.inr ⟨u,hu,hv⟩⟩,fun hd => hh.elim
      (fun hne => hd.2 u (mem_erase.mpr ⟨hne,ha hu⟩) hv) (fun h => h hd.1)⟩
  linarith only [hh,he,hl]

def adjustedCost (L M B A : Finset V) (a y w : V) (t : Bool) : ℚ :=
  72 * mass (D.adjusted (L ∪ M) (A ∪ B) a y w t) + 44 * mass (D.adjusted L A a y w t)

theorem drop {L M B : Finset V} (H : D.Ready R a y w) (t : Bool)
    (hs : L ∪ M ⊆ R) (ha : A ∪ B ⊆ R) (hn : a ∉ L ∪ M) (hm : a ∈ A) :
    D.adjustedCost L M B A a y w t ≤ D.weight L M B A - 58 * halfPow (R.card + 2) := by
  have hh := D.payment_drop H t hs ha hn (mem_union_left _ hm)
  have ht := D.payment_drop H t (show L ⊆ R from Subset.trans subset_union_left hs)
    (show A ⊆ R from Subset.trans subset_union_left ha) (fun h => hn (mem_union_left _ h)) hm
  rw [Credits.halfPow_succ (R.card + 2)] at hh ht
  unfold adjustedCost weight
  linarith only [hh,ht]

end
end Tuza.Tickets.Tests
