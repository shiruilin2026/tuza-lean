import Tuza.LocalFunding
import Tuza.RegularLocal

/-! # Integer upper counts of heads purchases (§23)

Lists use one summand per transaction, with repetitions across lists.
A substitution need only expose its net change, even if the edge used as
the replacement depends on the rest of the cover. -/

namespace Tuza.Cut
open Finset Signs Sym2
open scoped BigOperators
noncomputable section
variable {V α β γ ι : Type*} {d e k n : ℕ}

/-- The value may read at most d fixed vertex bits. -/
def Reads (d : ℕ) (f : (V → Bool) → α) : Prop :=
  ∃ W : Finset V, W.card ≤ d ∧ ∀ c c' : V → Bool, (∀ v ∈ W, c v = c' v) → f c = f c'

namespace Reads
variable {f : (V → Bool) → α} {g : (V → Bool) → β}

theorem mono (hf : Reads d f) (hd : d ≤ e) : Reads e f := by
  obtain ⟨s, hs, h⟩ := hf
  exact ⟨s, hs.trans hd, h⟩

theorem const (v : α) : Reads d (fun _ : V → Bool => v) :=
  ⟨∅, by simp, fun _ _ _ => rfl⟩

theorem map (hf : Reads d f) (p : α → β) : Reads d (fun c => p (f c)) := by
  obtain ⟨s, hs, h⟩ := hf
  exact ⟨s, hs, fun c c' ht => congrArg p (h c c' ht)⟩

theorem pair (hf : Reads d f) (hg : Reads e g) (p : α → β → γ) :
    Reads (d + e) (fun c => p (f c) (g c)) := by
  classical
  obtain ⟨s, hs, h⟩ := hf
  obtain ⟨t, ht, h'⟩ := hg
  refine ⟨s ∪ t, (card_union_le _ _).trans (Nat.add_le_add hs ht), fun c c' hx => ?_⟩
  dsimp only
  rw [h c c' (fun v hv => hx v (mem_union_left _ hv)),
    h' c c' (fun v hv => hx v (mem_union_right _ hv))]

theorem over (S : Finset ι) (a : ι → (V → Bool) → α)
    (h : ∀ i ∈ S, Reads d (a i)) (b : (V → Bool) → β)
    (hb : ∀ c c', (∀ i ∈ S, a i c = a i c') → b c = b c') :
    Reads (S.card * d) b := by
  classical
  unfold Reads at h
  choose! W hw hW using h
  refine ⟨S.biUnion W, card_biUnion_le.trans ?_, ?_⟩
  · exact (sum_le_sum hw).trans (by simp)
  exact fun c c' hx => hb c c' fun i hi =>
    hW i hi c c' (fun v hv => hx v (mem_biUnion.mpr ⟨i, hi, hv⟩))

theorem same (r : Sym2 V) : Reads 2 (fun c => Cut.same c r) := by
  classical
  induction r using Sym2.ind with | h x y =>
  exact ⟨{x, y}, card_le_two, fun c c' h => by simp [h x (by simp), h y (by simp)]⟩

theorem binary [DecidableEq α] {a b : (V → Bool) → Finset α}
    (ha : Reads d a) (hb : Reads e b) :
    Reads (d + e) (fun c => a c ∪ b c) := ha.pair hb (· ∪ ·)

end Reads

namespace IntegerBill
variable {m : ℕ} {B L : ℝ} {f : Cube m → ℝ}

theorem relax (h : IntegerBill d B f) (hd : d ≤ e) (hb : B ≤ L) : IntegerBill e L f := by
  obtain ⟨k, s, g, hk, hs, H, hf⟩ := h
  exact ⟨k, s, g, hk.trans hb, fun i => (hs i).trans hd, H, hf⟩

theorem zero (m d : ℕ) : IntegerBill d 0 (fun _ : Cube m => 0) :=
  ⟨0, fun _ => ∅, fun _ _ => 0, by simp, by simp, by simp, by simp⟩

theorem list (S : Finset ι) (a : ι → Cube m → ℝ)
    (h : ∀ i ∈ S, IntegerBill d B (a i)) :
    IntegerBill d (S.card * B) (fun x => ∑ i ∈ S, a i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero m d
  | @insert i S hi ih =>
    have hh := (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))
    simpa only [max_self, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, sum_insert hi, add_comm B] using hh

variable [Fintype V]
theorem term {u : (V → Bool) → ℤ} (h : Reads d u) :
    IntegerBill d 1 (fun x => ((u (color x)) : ℝ)) := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨1, fun _ => s.image (Fintype.equivFin V), fun _ x => u (color x), by simp,
    fun _ => card_image_le.trans hs,
    fun _ x y hh => h _ _ fun v hv => hh _ (mem_image_of_mem _ hv), by simp⟩

theorem natural {u : (V → Bool) → ℕ} (h : Reads d u) :
    IntegerBill d 1 (fun x => ((u (color x)) : ℝ)) := by
  simpa only [Int.cast_natCast] using term (h.map (Nat.cast : ℕ → ℤ))

theorem sum_cards (S : Finset ι) (a : ι → (V → Bool) → Finset α)
    (h : ∀ i ∈ S, Reads d (fun c => (a i c).card)) :
    IntegerBill d S.card (fun x => ∑ i ∈ S, ((a i (color x)).card : ℝ)) := by
  simpa only [mul_one] using list S (fun i x => ((a i (color x)).card : ℝ))
    (fun i hi => natural (h i hi))
end IntegerBill

variable [Fintype V]
abbrev Trader (V α : Type*) := (V → Bool) → Finset α

/-- A bound on an actual purchase and a local expression for that bound. -/
structure Counts (d : ℕ) (B : ℝ) (P : Trader V α) (u : (V → Bool) → ℝ) : Prop where
  upper : ∀ c, ((P c).card : ℝ) ≤ u c
  terms : IntegerBill d B (fun x => u (color x))

namespace Counts
variable {B L : ℝ} {P Q : Trader V α} {u v : (V → Bool) → ℝ}

theorem relax (h : Counts d B P u) (hd : d ≤ e) (hb : B ≤ L) : Counts e L P u :=
  ⟨h.upper, h.terms.relax hd hb⟩

theorem of_size (h : Reads d (fun c => (P c).card)) :
    Counts d 1 P (fun c => (P c).card) := ⟨fun _ => le_rfl, IntegerBill.natural h⟩

theorem of_purchase (h : Reads d P) : Counts d 1 P (fun c => (P c).card) :=
  of_size (h.map Finset.card)

theorem union [DecidableEq α] (h : Counts d B P u) (j : Counts e L Q v) :
    Counts (max d e) (B + L) (fun c => P c ∪ Q c) (fun c => u c + v c) := by
  refine ⟨fun c => ?_, h.terms.add j.terms⟩
  exact le_trans (by exact_mod_cast card_union_le (P c) (Q c)) (add_le_add (h.upper c) (j.upper c))

theorem list [DecidableEq α] (S : Finset ι) (a : ι → Trader V α) (q : ι → (V → Bool) → ℝ)
    (h : ∀ i ∈ S, Counts d B (a i) (q i)) :
    Counts d (S.card * B) (fun c => S.biUnion fun i => a i c) (fun c => ∑ i ∈ S, q i c) := by
  refine ⟨fun c => ?_, IntegerBill.list S (fun i x => q i (color x)) (fun i hi => (h i hi).terms)⟩
  have hh : ((S.biUnion fun i => a i c).card : ℝ) ≤ ∑ i ∈ S, ((a i c).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  exact hh.trans (sum_le_sum fun i hi => (h i hi).upper c)

theorem purchases [DecidableEq α] (S : Finset ι) (a : ι → Trader V α)
    (h : ∀ i ∈ S, Reads d (fun c => (a i c).card)) :
    Counts d S.card (fun c => S.biUnion fun i => a i c)
      (fun c => ∑ i ∈ S, ((a i c).card : ℝ)) := by
  simpa only [mul_one] using list S a (fun i c => ((a i c).card : ℝ))
    (fun i hi => of_size (h i hi))

/-- Each step is charged only for a local net change. No condition on
the dependence of the actual replacement edges is needed. -/
theorem step (h : Counts d B P u) (δ : (V → Bool) → ℤ) (ht : Reads e δ)
    (hs : ∀ c, ((Q c).card : ℝ) ≤ (P c).card + (δ c : ℝ)) :
    Counts (max d e) (B + 1) Q (fun c => u c + (δ c : ℝ)) :=
  ⟨fun c => (hs c).trans (add_le_add_left (h.upper c) _), h.terms.add (IntegerBill.term ht)⟩
/-- Telescoping over ordered substitutions allows overlapping canceled sets
as long as each step is valid against the purchase then present. -/
theorem ordered (A : ℕ → Trader V α) (δ : ℕ → (V → Bool) → ℤ)
    (h : Counts d B (A 0) u) (ht : ∀ i < n, Reads e (δ i))
    (hs : ∀ i < n, ∀ c, ((A (i + 1) c).card : ℝ) ≤ (A i c).card + (δ i c : ℝ)) :
    Counts (max d e) (B + n) (A n) (fun c => u c + ∑ i ∈ range n, (δ i c : ℝ)) := by
  have hδ := IntegerBill.list (range n) (fun i x => (δ i (color x) : ℝ))
    (fun i hi => IntegerBill.term (ht i (mem_range.mp hi)))
  rw [card_range, mul_one] at hδ
  refine ⟨fun c => ?_, h.terms.add hδ⟩
  have hh : ∑ i ∈ range n, (((A (i + 1) c).card : ℝ) - (A i c).card) ≤
      ∑ i ∈ range n, (δ i c : ℝ) :=
    sum_le_sum fun i hi => sub_le_iff_le_add'.mpr (hs i (mem_range.mp hi) c)
  rw [sum_range_sub (fun i => ((A i c).card : ℝ))] at hh
  exact (sub_le_iff_le_add'.mp hh).trans (add_le_add_left (h.upper c) _)

end Counts
end
end Tuza.Cut
