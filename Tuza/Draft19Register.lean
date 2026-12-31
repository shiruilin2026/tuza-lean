import Tuza.Draft19Pool
import Tuza.Joint18Mixed

/-! ## Insert the G/Z obligations into the common §18 register

This construction preserves the prior choices of endpoints and permits
multiple sites to have the very same released base. The disjointness
conditions concern the sites or contacts, never the bases. -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}
variable {J H : Type*} [Fintype J] [Fintype H]
    {E : Finset (Edges V)} {red : Edges V → Sym2 V}
    (h : IsOptimal (triangles G) F)
    (P : ∀ i : E, C.TicketSite i.val)
    (W : C.TicketSheet H)
    (B : C.PrimeBatch J)

def Fresh (_P : ∀ i : E, C.TicketSite i.val) (W : C.TicketSheet H) :=
  ∀ j, ∀ i : E, (W.row j).demand ∉ i.val

def Late (P : ∀ i : E, C.TicketSite i.val) :=
  ∀ i j, ((P i).request j).role = .late

variable (ho : Fresh P W) (hp : Late P)

def attach (ho : Fresh P W) : C.TicketSheet (TicketSite.Slots P ⊕ H) where
  row := Sum.elim (TicketSite.row P) W.row
  distinct := by
    have cross (i : TicketSite.Slots P) (j : H) :
        (TicketSite.row P i).contact ≠ (W.row j).contact := by
      intro he
      have hh := (W.row j).own_demand h.feasible (P i.1).single ((P i.1).demand i.2)
        (he ▸ (TicketSite.row P i).mem_demand)
      exact ho j i.1 (hh ▸ (P i.1).demand i.2)
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (TicketSite.distinct P h.feasible he)
    · exact (cross i j he).elim
    · exact (cross j i he.symm).elim
    exact congrArg Sum.inr (W.distinct he)
  b := W.b
  x := W.x
  ne := W.ne
  base := W.base

include h ho hp
variable {X : C.MarkBuy}

omit [Fintype H] in
theorem no_prime (hn : ∀ j, (W.row j).role ≠ .prime) :
    ∀ j, ((attach h P W ho).row j).role ≠ .prime := by
  rintro (i|i)
  · simp [attach,TicketSite.row,hp i.1 i.2]
  exact hn i

omit [Fintype H] in
theorem separated (hs : W.Separate) : (attach h P W ho).Separate := by
  rintro (i|i) (j|j) hi hj
  · simp [attach,TicketSite.row,hp i.1 i.2] at hi
  · simp [attach,TicketSite.row,hp i.1 i.2] at hi
  · simp [attach,TicketSite.row,hp j.1 j.2] at hj
  exact hs i j hi hj

theorem ready (hx : W.ready W.plain X) :
    (attach h P W ho).ready (attach h P W ho).plain X := by
  intro σ c
  rintro (i|i) hi
  · have hh := hi.1
    simp [attach,TicketSite.row,hp i.1 i.2] at hh
  exact hx σ c i hi

theorem safe {b σ c} (hx : W.safe W.plain X b σ c T) :
    (attach h P W ho).safe (attach h P W ho).plain X b σ c T := by
  cases b
  · exact hx
  obtain ⟨e,he,hm,hc⟩ := hx
  refine ⟨e,he,hm,?_⟩
  rintro (i|i) hi
  · have hh := hi.1
    simp [attach,TicketSite.row,hp i.1 i.2] at hh
  exact hc i hi

omit hp [Fintype J] [Fintype H] in
theorem no_collision (he : ∀ i, B.single i ∉ E) (hd : ∀ i j, B.contact i ≠ (W.row j).contact) :
    ∀ i j, B.contact i ≠ ((attach h P W ho).row j).contact := by
  rintro i (j|j)
  · intro hh
    have hu := B.demand h i (N := TicketSite.row P j) hh.symm
    have hq := (TicketSite.row P j).owner h.feasible (B.rule i).single hu
      (P j.1).single ((P j.1).demand j.2) (TicketSite.row P j).mem_demand
    exact he i (hq.symm ▸ j.1.property)
  exact hd i j

set_option maxHeartbeats 620000 in
theorem register {d : ℕ} {n : ℝ} {x : C.MarkTally}
    (he : ∀ i, B.single i ∉ E) (hd : ∀ i j, B.contact i ≠ (W.row j).contact)
    (hn : ∀ j, (W.row j).role ≠ .prime) (hs : W.Separate)
    (hx : W.ready W.plain X) (hl : C.MarkBound X x d n) :
    ∃ (Y : C.MarkBuy) (u : C.MarkTally) (tariff : J → ℚ),
      C.MarkBound Y u (max d 21) (n + C.release.card + 3 * B.pairs.card) ∧
      (∀ i, tariff i = 43/4 ∨ tariff i = 12) ∧
      C.tallyWeight u + ((∑ i ∈ B.singlesLeft, tariff i : ℚ) : ℝ) ≤
        C.tallyWeight x + 14 * C.release.card + 28 * Fintype.card J +
        ((∑ i, (P i).fee : ℚ) : ℝ) + ((∑ j, (W.row j).role.rate : ℚ) : ℝ) ∧
      (∀ b σ c T, W.safe W.plain X b σ c T → ¬Disjoint T (Y b σ c)) ∧
      (∀ b σ c j, (W.row j).required b c → ¬Disjoint (W.row j).contact (Y b σ c)) ∧
      (∀ b σ c (i : E) T, (P i).Due T b c → ¬Disjoint T (Y b σ c)) ∧
      (∀ (K : C.BlockKit) b σ c i, B.request i ∈ B.pairs →
        ¬K.secured b σ c (B.request i) → ¬Disjoint (B.request i) (Y b σ c)) ∧
      ∀ (K : C.BlockKit) b σ c i, ¬K.secured b σ c (B.contact i) →
        ¬Disjoint (B.contact i) (Y b σ c) := by
  let L := attach h P W ho
  have hf := no_collision h P W B ho he hd
  obtain ⟨Y,t,hb,hw,h₁,h₂,h₃,h₄⟩ := B.merged_payment h L (no_prime h P W ho hp hn) hf
    (separated h P W ho hp hs) (ready h P W ho hp hx) hl
  refine ⟨Y,t,fun i => (B.merge h L hf).unpairedRate (.inl i),hb,
    fun i => (B.merge h L hf).unpaired_bounds _,?_,
    fun b σ c T hT => h₁ b σ c T (safe h P W ho hp hT),
    fun b σ c j => h₂ b σ c (.inr j),?_,h₃,h₄⟩
  · rw [Fintype.sum_sum_type] at hw
    simp only [L,attach,Sum.elim_inl,Sum.elim_inr,TicketSite.charge,Rat.cast_add,←add_assoc] at hw
    exact hw
  rintro b σ c i T ⟨j,rfl,hj⟩
  exact h₂ b σ c (.inl ⟨i,j⟩) hj

end
end Tuza.ColorPlan.Draft19
