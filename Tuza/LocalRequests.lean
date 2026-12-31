import Tuza.HeadScreen
import Tuza.LateLists

/-! # Locality of ordinary activations and restricted substitutions (§§19, 23)

The retained protection of E may depend on arbitrarily many other
decisions. Only the cardinality of its companion payment is used here.
-/

namespace Tuza.Cut.Reads
variable {V α β γ : Type*} {n m : ℕ} {u : (V → Bool) → α} {v : (V → Bool) → β}

theorem by_two (hu : Reads n u) (hv : Reads m v) (w : (V → Bool) → γ)
    (h : ∀ c t, u c = u t → v c = v t → w c = w t) :
    Reads (n + m) w := by
  obtain ⟨W, hw, hW⟩ := hu.pair hv Prod.mk
  refine ⟨W, hw, fun c t ht => ?_⟩
  obtain ⟨hc, hd⟩ := Prod.mk.inj (hW c t ht)
  exact h c t hc hd

theorem by_one (hu : Reads n u) (w : (V → Bool) → γ)
    (h : ∀ c t, u c = u t → w c = w t) :
    Reads n w := by
  obtain ⟨W, hw, hW⟩ := hu
  exact ⟨W, hw, fun c t ht => h c t (hW c t ht)⟩

end Tuza.Cut.Reads

namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open scoped BigOperators
noncomputable section
variable {I J V : Type*}
  {G : SimpleGraph V} {b x a y z : V} {e f g r p q : Sym2 V} {side : Bool}

theorem act_local (e f : Sym2 V) : Cut.Reads 4 (act e f) :=
  (Cut.Reads.same e).pair (Cut.Reads.same f) (fun x y => x = false ∧ y = false)

theorem buy_local {P : Test I (V → Bool)} {D : ℕ} {s : Draw I} {coin : Bool}
    (h : Cut.Reads D (P coin s)) (e : Sym2 V) :
    Cut.Reads D (buy P e coin s) :=
  h.by_one _ (fun c t hh => by
    classical
    dsimp only [buy]
    exact if_congr (iff_of_eq hh) rfl rfl)

theorem long_local (I : Type*) (e : Sym2 V) (s : Draw I) :
    Cut.Reads 2 (long I e true s) :=
  buy_local ((Cut.Reads.same e).map (· = false)) e

theorem direct_local (R : Rule) (i : I) (s : Draw I) (e f r : Sym2 V) :
    Cut.Reads 4 (direct R i e f r true s) :=
  buy_local ((act_local e f).map (fun A => R.policy.granted true (s i) ∧ A)) r

theorem complementary_local (R : Rule) (i : I) (s : Draw I) (e f : Sym2 V) :
    Cut.Reads 4 (complementary R i e f true s) :=
  buy_local ((act_local e f).map (fun A => ¬R.policy.granted true (s i) ∧ A)) f

theorem own_local (I : Type*) (a x y : V) (s : Draw I) :
    Cut.Reads 4 (ownE I a x y true s) :=
  buy_local ((act_local s(a, y) s(x, y)).map (fun A => true = true ∧ A)) _

/-- Only two activations for the base and the independent request. -/
theorem three_tests (b x a z : V) (e f : Sym2 V) (side : Bool) :
    Cut.Reads 8 (fun c => ((joint b a x c, lightOn b x z side c), act e f c)) := by
  have h : Cut.Reads 4 (fun c => (joint b a x c, lightOn b x z side c)) := by
    classical
    refine ⟨{b, x, a, z}, ?_, ?_⟩
    · have := card_insert_le b ({x, a, z} : Finset _)
      have := card_insert_le x ({a, z} : Finset _)
      have : ({a, z} : Finset _).card ≤ 2 := card_le_two
      omega
    intro c t ht
    cases side <;> simp [lightOn, joint, Simultaneous, ht b (by simp), ht x (by simp),
      ht a (by simp), ht z (by simp)]
  exact h.pair (act_local e f) Prod.mk

variable [DecidableEq V]

theorem ordinary_local (b x a z : V) (e f r : Sym2 V) (side : Bool) (N : Neighbor)
    (i : I) (s : Draw I) :
    Cut.Reads 8 (ordinaryBuy b x a z e f r side N i true s) := by
  apply (three_tests b x a z e f side).by_one
  intro c t hh
  obtain ⟨h₀, h₃⟩ := Prod.mk.inj hh
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h₀
  classical
  dsimp only [ordinaryBuy, direct, buy]
  exact congrArg₂ (· ∪ ·) (if_congr (by simp [baseTake, h₁, h₂]) rfl rfl)
    (if_congr (by simp [take, h₃]) rfl rfl)

theorem merged_local (b x a z : V) (e f q r : Sym2 V) (side : Bool) (P : Policy)
    (i : I) (s : Draw I) :
    Cut.Reads 8 (merged b x a z e f q r side P i true s) := by
  apply (three_tests b x a z e f side).by_one
  intro c t hh
  obtain ⟨h₀, h₃⟩ := Prod.mk.inj hh
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h₀
  classical
  dsimp only [merged, replace, buy]
  refine if_congr (by simp [saveEvent, overlap, h₁, h₂, h₃]) rfl ?_
  exact congrArg₂ (· ∪ ·) (if_congr (by simp [baseTake, h₁, h₂]) rfl rfl)
    (if_congr (by simp [take, h₃]) rfl rfl)

theorem revised_size (b x a z : V) (e f : Sym2 V) (side : Bool)
    (U : Purchase I V) (P : Policy) (i : I) (s : Draw I) :
    Cut.Reads 8 (fun c => (revised b x a z e f side U P i true s c).card) := by
  apply (three_tests b x a z e f side).by_one
  intro c t hh
  obtain ⟨h₀, h₃⟩ := Prod.mk.inj hh
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h₀
  classical
  dsimp only [revised, replace, buy]
  rw [apply_ite Finset.card, apply_ite Finset.card]
  refine if_congr (by simp [take, overlap, h₁, h₃]) (by simp) (congrArg Finset.card ?_)
  exact congrArg₂ (· ∪ ·) (if_congr (by simp [baseTake, h₁, h₂]) rfl rfl)
    (if_congr (by simp [take, h₃]) rfl rfl)

end
end Tuza.Requests
