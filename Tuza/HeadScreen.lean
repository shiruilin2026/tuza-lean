import Tuza.ChargeLocal
import Tuza.OrdinaryTotal

/-! # Reducing heads decisions to the named contacts (§23)

On heads, coverage by the blue edges and the blocks depends only on
the endpoint colors of the contact. Therefore one can choose a cheapest
representative for each pattern of these local tests. This also applies
to existence proofs of plans for which the exact implementation is hidden.
-/

namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators
noncomputable section
variable {V ι α β : Type*} {D : ℕ} [Fintype V]

omit [Fintype V] in
theorem Cut.Reads.cheapest [Finite V] {f : (V → Bool) → α} (h : Reads D f)
    (P : Cut.Trader V β) :
    ∃ Q : Cut.Trader V β, Reads D Q ∧ ∀ c, (Q c).card ≤ (P c).card ∧
      ∃ t, f t = f c ∧ Q c = P t := by
  classical
  let := Fintype.ofFinite V
  let S (a : α) := univ.filter fun t => f t = a
  have hh (a) (ha : (S a).Nonempty) := exists_min_image (S a) (fun t => (P t).card) ha
  choose! t ht hmin using hh
  refine ⟨_, h.map (fun a => P (t a)), fun c => ?_⟩
  have hc : c ∈ S (f c) := by simp [S]
  exact ⟨hmin _ ⟨c, hc⟩ _ hc, _, (mem_filter.mp (ht _ ⟨c, hc⟩)).2, rfl⟩

namespace ColorPlan
open Tuza.Requests
variable [DecidableEq V] {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T : Edges V} {e f k : Sym2 V}

theorem BlockKit.same_secured (K : C.BlockKit) (σ : C.B → Fin 3)
    {c t : V → Bool} (hh : ∀ r ∈ T, Cut.same c r = Cut.same t r) :
    K.secured true σ c T ↔ K.secured true σ t T := by
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  have hm : r ∈ K.buy true σ c ↔ r ∈ K.buy true σ t := by
    simp only [BlockKit.buy, mem_biUnion, Block.buy, Block.allEdges, true_or, ↓reduceIte,
      Cut.select,
      mem_filter, hh r hr]
  rw [hh r hr, hm]

/-- Values on genuine triangles only. Degenerate entries may be
supplied by an abstract pair of tests and never create a duty. -/
def faces (G : SimpleGraph V) (T : Edges V) (c : V → Bool) : Edges V :=
  if T ∈ triangles G then T.filter (fun r => Cut.same c r = true) else ∅

theorem faces_local (G : SimpleGraph V) (T : Edges V) : Cut.Reads 3 (faces G T) := by
  by_cases ht : T ∈ triangles G
  case neg =>
    rw [show faces G T = (fun _ => ∅) by ext; simp [faces, ht]]
    exact Cut.Reads.const _
  obtain ⟨a, b, x, _, _, _, rfl⟩ := (mem_triangles G).mp ht
  refine ⟨{a, b, x}, (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two), ?_⟩
  intro c t h
  ext r
  by_cases hr : r ∈ tri a b x
  · have hs : Cut.same c r = Cut.same t r := by
      simp only [tri, mem_insert, mem_singleton] at hr
      rcases hr with rfl|rfl|rfl <;>
        simp only [Cut.same_mk, h a (by simp), h b (by simp), h x (by simp)]
    simp [faces, ht, hr, hs]
  simp [faces, ht, hr]

theorem faces_same {c t : V → Bool} (ht : T ∈ triangles G)
    (h : faces G T c = faces G T t) : ∀ r ∈ T, Cut.same c r = Cut.same t r := by
  intro r hr
  have hh := congrArg (fun U => r ∈ U) h
  simpa [faces, ht, hr] using hh

def trace (G : SimpleGraph V) (U : Finset (Edges V)) (c : V → Bool) :=
  fun i : U => faces G i.val c

theorem trace_local (G : SimpleGraph V) (U : Finset (Edges V)) :
    Cut.Reads (U.card * 3) (trace G U) := by
  exact Cut.Reads.over U (faces G) (fun i _ => faces_local G i) _
    fun _ _ h => funext (fun i => h i.val i.property)

theorem trace_secured {U : Finset (Edges V)} {c t : V → Bool} (ht : T ∈ triangles G)
    (hT : T ∈ U) (hh : trace G U c = trace G U t) (K : C.BlockKit) (σ : C.B → Fin 3) :
    K.secured true σ c T ↔ K.secured true σ t T :=
  K.same_secured σ (faces_same ht (congrFun hh ⟨T, hT⟩))

def NamedHeads (C : ColorPlan G F) (S : Edges V) (U : Finset (Edges V)) : Prop :=
  ∀ (K : C.BlockKit) σ c T e k, C.Incidence S T e k → ¬K.secured true σ c T → T ∈ U

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Consent I V} {p : ℚ}

def LocalConsent (C : ColorPlan G F) (S : Edges V) (A : Consent I V) (p : ℚ) (D : ℕ) :=
  ∃ P : Purchase I V, bill P ≤ p ∧ (∀ s, Cut.Reads D (P true s)) ∧
    ∀ (K : C.BlockKit) b σ c s T e k, C.Incidence S T e k → ¬K.secured b σ c T →
      Disjoint T (P b s c) → SinglePartner F S T ∧ A T b s

theorem WithConsent.on_list {U : Finset (Edges V)}
    (H : C.WithConsent S A p) (hU : C.NamedHeads S U) (hd : U.card * 3 ≤ D) :
    C.LocalConsent S A p D := by
  obtain ⟨P, hp, h⟩ := H
  choose Q hQ hq using fun s => (trace_local G U).cheapest (P true s)
  let B : Purchase I V := fun b => if b then Q else P false
  refine ⟨B, le_trans ?_ hp, fun s => (hQ s).mono hd, ?_⟩
  · apply price_mono
    rintro (_|_) s c
    · exact le_rfl
    exact Nat.cast_le.mpr (hq s c).1
  intro K b σ c s T e k I hn hdis
  cases b
  · exact h K false σ c s T e k I hn hdis
  obtain ⟨t, ht, he⟩ := (hq s c).2
  have hs := trace_secured I.1 (hU K σ c T e k I hn) ht K σ
  exact h K true σ t s T e k I (fun hh => hn (hs.mp hh)) (he ▸ (show Disjoint T (Q s c) from hdis))

end ColorPlan
end
end Tuza
