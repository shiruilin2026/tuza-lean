import Tuza.RequestTicket

/-! # Grouping Z and G by paired red (§§19, 21)

An active short contact has its red monochromatic and its third vertex
in the other color class. Buy that red once for all members of its group.
Repeated third vertices can only lower the price. -/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open Credits (bit halfPow)
open scoped BigOperators
noncomputable section
variable {I V J : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {a u x y : V} {r : Sym2 V}

def anyRed (a u : V) (P : Finset V) : Event V := fun c => ∃ v ∈ P, onRed a u v c

theorem any_mass (hu : u ≠ a) (P : Finset V) (ha : a ∉ P) (hp : u ∉ P) :
    mass (anyRed a u P) = 1/2 - halfPow P.card / 2 := by
  have h := partition (spin a u true) (anyRed a u P)
  have h₁ : (fun c => spin a u true c ∧ anyRed a u P c) = anyRed a u P := by
    ext c
    exact ⟨And.right, fun ⟨v, hv, hc⟩ => ⟨hc.1, v, hv, hc⟩⟩
  have h₂ : (fun c => spin a u true c ∧ ¬ anyRed a u P c) =
      fun c => ∀ v ∈ insert u P, spin a v true c := by
    ext c
    simp only [anyRed, onRed, forall_mem_insert]
    constructor
    · rintro ⟨hs, hn⟩
      refine ⟨hs, fun v hv => ?_⟩
      exact (neg_spin (t := false) c).mpr fun he => hn ⟨v, hv, hs, he⟩
    rintro ⟨hs, ht⟩
    exact ⟨hs, fun ⟨v, hv, _, he⟩ => (neg_spin (t := false) c).mp (ht v hv) he⟩
  rw [h₁, h₂, all_spins a (insert u P) (fun _ => true) (by simp [hu.symm, ha]),
    card_insert_of_notMem hp, Credits.halfPow_succ, spin_mean hu] at h
  linarith only [h]

def tips (S : Finset J) (l m : J → V) := S.image l ∪ S.image m

omit [Fintype V] in
theorem tips_size (S : Finset J) (l m : J → V) : (tips S l m).card ≤ 2 * S.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

def grouped (I : Type*) (a u : V) (S : Finset J) (l m : J → V) : Purchase I V :=
  buy (fun _ _ c => anyRed a u (tips S l m) c) s(a, u)

omit [DecidableEq I] [Fintype I] [Fintype V] in
theorem group_hits {S : Finset J} {l m : J → V} {j : J} (hj : j ∈ S)
    (coin : Bool) (s : Draw I) (c : V → Bool)
    (ha : act s(l j, a) s(l j, u) c ∨ act s(m j, a) s(m j, u) c) :
    Hits (grouped I a u S l m coin s c) (tri (l j) a u) ∧
    Hits (grouped I a u S l m coin s c) (tri (m j) a u) := by
  have hr : s(a, u) ∈ grouped I a u S l m coin s c := by
    apply mem_buy
    rw [act_label, act_label] at ha
    rcases ha with h|h
    · exact ⟨l j, mem_union_left _ (mem_image_of_mem l hj), h⟩
    exact ⟨m j, mem_union_right _ (mem_image_of_mem m hj), h⟩
  exact ⟨⟨_, hr, by simp [tri]⟩, ⟨_, hr, by simp [tri]⟩⟩

theorem group_price (I : Type*) [DecidableEq I] [Fintype I]
    (hu : u ≠ a) (S : Finset J) (l m : J → V)
    (hl : ∀ j ∈ S, l j ≠ a ∧ l j ≠ u) (hm : ∀ j ∈ S, m j ≠ a ∧ m j ≠ u) :
    bill (grouped I a u S l m) = 58 * (1 - halfPow (tips S l m).card) := by
  have hq {v} (hv : v ∈ tips S l m) : v ≠ a ∧ v ≠ u := by
    rcases mem_union.mp hv with h|h
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact hl j hj
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact hm j hj
  rw [grouped, bill_buy, charge_always]
  change 116 * mass (anyRed a u (tips S l m)) = _
  rw [any_mass hu _ (fun h => (hq h).1 rfl) (fun h => (hq h).2 rfl)]
  ring

theorem group_budget (I : Type*) [DecidableEq I] [Fintype I]
    (hu : u ≠ a) (S : Finset J) (l m : J → V) (hs : 2 ≤ S.card)
    (hl : ∀ j ∈ S, l j ≠ a ∧ l j ≠ u) (hm : ∀ j ∈ S, m j ≠ a ∧ m j ≠ u) :
    bill (grouped I a u S l m) ≤ 28 * S.card := by
  rw [group_price I hu S l m hl hm]
  rcases hs.eq_or_lt with h|h
  · have ht := Credits.halfPow_anti (tips_size S l m)
    rw [← h] at ht ⊢
    norm_num [halfPow] at ht ⊢
    linarith only [ht]
  have hn : (3 : ℚ) ≤ S.card := by exact_mod_cast h
  linarith only [hn, Credits.halfPow_nonneg (tips S l m).card]

section
variable (S : Finset J) (red : J → Sym2 V)

def groupAt (r : Sym2 V) := S.filter fun i => red i = r

def alone (i : J) := i ∈ S ∧ (groupAt S red (red i)).card = 1

omit [Fintype V] in
theorem either_grouped {i : J} (hi : i ∈ S) :
    alone S red i ∨ 2 ≤ (groupAt S red (red i)).card := by
  have hp := card_pos.mpr (show (groupAt S red (red i)).Nonempty from
    ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩)
  exact or_iff_not_imp_right.mpr fun hn => ⟨hi, by omega⟩

/-- A shared basic contact forces the paired reds to coincide, so no
other ungrouped requester can be on the other side. -/
theorem no_other {i j : J} (hi : alone S red i) (hj : j ∈ S) (hn : i ≠ j)
    {e f g l : Sym2 V} {G : SimpleGraph V} {F : GroupFamily (Sym2 V)}
    (hr : red i ∉ extended G F) (hg : g ∈ occupied F) (hl : l ∈ occupied F)
    (he : ({e, f, red i} : Finset _) = {g, l, red j}) : False := by
  have hm : red i ∈ ({g, l, red j} : Finset _) := by rw [← he]; simp
  rw [mem_insert, mem_insert, mem_singleton] at hm
  have hq := (hm.resolve_left fun h => hr (mem_union_left _ (h.symm ▸ hg))).resolve_left
    fun h => hr (mem_union_left _ (h.symm ▸ hl))
  exact hn (card_le_one.mp hi.2.le _ (mem_filter.mpr ⟨hi.1, rfl⟩)
    _ (mem_filter.mpr ⟨hj, hq.symm⟩))

end
end
end Tuza.Requests
