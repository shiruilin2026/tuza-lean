import Tuza.RequestMerge

/-! # Coinciding light tip and fourth vertex (§19)

The light user's separate account protecting E remains untouched.
Its paid edge selects a replacement which hits the other contacts,
including the light contact whenever required. -/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open Credits (bit)
open scoped BigOperators
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {b x a y : V}
  {e f r : Sym2 V} {side : Bool}

def select (b x a y : V) (U : Finset (Sym2 V)) :=
  if s(x, y) ∈ U then s(b, a) else if s(x, a) ∈ U then s(b, y) else s(b, x)

def keep (U : Purchase I V) (a x y : V) :=
  ∀ s c, act s(a, y) s(x, y) c → Hits (U true s c) {s(a, y), s(x, y), s(x, a)}

omit [DecidableEq I] [Fintype I] [Fintype V] in
theorem select_hits (b : V) (U : Finset (Sym2 V))
    (h : Hits U {s(a, y), s(x, y), s(x, a)}) :
    let B := U ∪ {select b x a y U}
    Hits B (tri b x a) ∧ Hits B (tri b x y) ∧
    Hits B {s(b, a), s(a, y), s(b, y)} ∧ Hits B {s(a, y), s(x, y), s(x, a)} := by
  dsimp only
  refine ⟨?_, ?_, ?_, h.left⟩
  · by_cases hxy : s(x, y) ∈ U
    · exact ⟨s(b, a), by simp [select, hxy], by simp [book_sides]⟩
    by_cases hxa : s(x, a) ∈ U
    · exact ⟨s(x, a), mem_union_left _ hxa, by simp [book_sides]⟩
    exact ⟨s(b, x), by simp [select, hxy, hxa], by simp [book_sides]⟩
  · by_cases hxy : s(x, y) ∈ U
    · exact ⟨s(x, y), mem_union_left _ hxy, by simp [book_sides]⟩
    by_cases hxa : s(x, a) ∈ U
    · exact ⟨s(b, y), by simp [select, hxy, hxa], by simp [book_sides]⟩
    exact ⟨s(b, x), by simp [select, hxy, hxa], by simp [book_sides]⟩
  by_cases hxy : s(x, y) ∈ U
  · exact ⟨s(b, a), by simp [select, hxy], by simp⟩
  by_cases hxa : s(x, a) ∈ U
  · exact ⟨s(b, y), by simp [select, hxy, hxa], by simp⟩
  obtain ⟨e, he, hm⟩ := h
  rw [mem_insert, mem_insert, mem_singleton] at hm
  have heq := hm.resolve_right fun h => h.elim (fun hh => hxy (hh ▸ he))
    (fun hh => hxa (hh ▸ he))
  exact ⟨s(a, y), mem_union_left _ (heq ▸ he), by simp⟩

omit [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V] in
theorem coincidence_bits (c : V → Bool) (hu : overlap b x a s(b, a) s(a, y) c) :
    c a = c x ∧ c a ≠ c b ∧ c b = c y ∧ lightOn b x y true c ∧ act s(a, y) s(x, y) c := by
  simp only [lightOn, ↓reduceIte, overlap, joint, act, Simultaneous, Cut.same_mk] at hu ⊢
  cases ha : c a <;> cases hb : c b <;> cases hx : c x <;> cases hy : c y <;>
    simp [ha, hb, hx, hy] at hu ⊢

/-- The retained account U is deliberately separate from this bill. -/
def revised (b x a y : V) (e f : Sym2 V) (side : Bool) (U : Purchase I V)
    (P : Policy) (i : I) : Purchase I V :=
  replace (baseTake I b x a y side) (take P i (act e f))
    (take P i (overlap b x a e f)) s(b, x) f
    (fun coin s c => select b x a y (U coin s c))

omit [DecidableEq I] [Fintype I] in
theorem revised_hits (h : IsOptimal (triangles G) F) (D : C.ShortMixed b x a y e f r)
    (L : Light C b x y side) (U : Purchase I V) (hu : keep U a x y)
    (n : ℕ) (hn : n ≤ 72) (i : I) (coin : Bool) (s : Draw I) (c : V → Bool) :
    let P := Policy.portion n hn
    let B := U coin s c ∪ revised b x a y e f side U P i coin s c
    Duties B b x a y e f r side coin c (P.granted coin (s i)) ∧
    (coin = true → act s(a, y) s(x, y) c → Hits B {s(a, y), s(x, y), s(x, a)}) := by
  obtain ⟨rfl, rfl, rfl, _, _⟩ := D.coincident h (by
    unfold Light at L
    split at L
    · exact .inr L
    exact .inl L)
  dsimp only
  refine ⟨?_, fun he hE => Hits.left (he.symm ▸ hu s c hE)⟩
  unfold revised replace
  split
  · rename_i hm
    have he : coin = true := by
      cases coin
      · simp [take, Policy.granted, Policy.portion] at hm
      exact rfl
    subst coin
    have hE := (coincidence_bits c hm.2).2.2.2.2
    obtain ⟨hJ, hK, hA, _⟩ := select_hits b _ (hu s c hE)
    exact ⟨fun _ => hJ, fun _ _ => hK, fun _ _ => hA⟩
  exact ⟨fun hj => Hits.right ⟨s(b, x), mem_union_left _ (mem_buy (.inl hj)), by simp [tri]⟩,
    fun hc hk => Hits.right ⟨s(b, x), mem_union_left _ (mem_buy (.inr ⟨hc, hk⟩)), by simp [tri]⟩,
    fun hp ha => Hits.right ⟨s(a, y), mem_union_right _ (mem_buy ⟨hp, ha⟩), by simp⟩⟩

theorem revised_bill (h : IsFeasible (triangles G) F) (D : C.ShortMixed b x a y e f r)
    (L : Light C b x y side) (U : Purchase I V) (n : ℕ) (hn : n ≤ 72) (i : I) :
    bill (revised b x a y e f side U (.portion n hn) i) ≤ 38 + (n : ℚ) / 4 - n / 8 := by
  unfold revised
  refine (replace_bill _ _ _ (fun _ _ _ h => ⟨.inl h.2.1, h.1, h.2.2⟩)).trans ?_
  rw [base_charge I D.toTicketUse L h (D.distinct h).2.2, charge_take, charge_take]
  change 38 + (Policy.portion n hn).weight * mass (act e f) -
    (Policy.portion n hn).weight * mass (overlap b x a e f) ≤ _
  rw [activation (D.triangle h), overlap_mass h D]
  norm_num [Policy.portion, Policy.weight]
  exact le_of_eq (by ring)

end
end Tuza.Requests
