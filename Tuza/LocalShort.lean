import Tuza.LocalLong
import Tuza.ShortBundle

/-! # A crossing cap for K groups and the singleton obligation test -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open Tuza.Requests (act act_local crossing)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {ι : Type*} {D : Finset ι} {E A L : ι → Sym2 V}

namespace ShortStars
variable (H : C.ShortStars D E A L) (M : ShortGrouping D L A)

def parity (x : Sym2 V ⊕ Sym2 V) : Bool := x.elim (fun _ => true) (fun _ => false)

def limited (x : Sym2 V ⊕ Sym2 V) (c : V → Bool) : Finset (Sym2 V) :=
  if 3 ≤ (M.group x).card then
    (if Cut.same c (edge x) = parity x then {edge x} else ∅)
  else purchase (E := E) M x c

theorem limited_local (x : Sym2 V ⊕ Sym2 V) :
    Cut.Reads 8 (limited (E := E) M x) := by
  classical
  by_cases hn : 3 ≤ (M.group x).card
  · exact ((Cut.Reads.same (edge x)).by_one _
      (fun c t h => by simp [limited, hn, h])).mono (by decide)
  have ha : Cut.Reads ((M.group x).card * 4) (active (E := E) M x) := by
    refine Cut.Reads.over (M.group x) (fun i => act (E i) (A i))
      (fun i _ => act_local _ _) _ ?_
    intro c t hh
    exact propext (exists_congr fun i => and_congr_right fun hi => iff_of_eq (hh i hi))
  refine (ha.by_one _ (fun c t h => ?_)).mono (by omega)
  simp [limited, hn, purchase, h]

include H
theorem limited_hits {t} (ht : t ∈ D) {c} (hc : act (E t) (A t) c) :
    ¬Disjoint ({E t, A t, L t} : Finset _) (limited (E := E) M (M.label t) c) := by
  unfold limited
  split
  · obtain ⟨_, _, _, B⟩ := H.valid t ht
    rcases M.valid _ ht with h|h
    · exact not_disjoint_iff.mpr ⟨L t, by simp, by
        simp [edge, h, parity, Tuza.Requests.red_same B.triangle c hc]⟩
    exact not_disjoint_iff.mpr ⟨A t, by simp, by simp [edge, h, parity, hc.2]⟩
  exact hits M ht hc

theorem limited_cost (hf : IsFeasible (triangles G) F)
    (x : Sym2 V ⊕ Sym2 V) (hn : 2 ≤ (M.group x).card) :
    116 * (𝔼 c, ((limited (E := E) M x c).card : ℚ)) +
      (58 + 11 / 2) * (M.group x).card ≤ 86 * (M.group x).card := by
  by_cases hh : 3 ≤ (M.group x).card
  case neg => simpa only [limited, hh, ↓reduceIte] using H.group_bill M hf x hn
  obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (M.group x).card)
  obtain ⟨_, _, _, B⟩ := H.valid t (mem_filter.mp ht).1
  have he : edge x ∈ G.edgeSet := by
    apply triangle_subset_edges G B.triangle
    rw [← (mem_filter.mp ht).2]
    rcases M.valid _ (mem_filter.mp ht).1 with h|h <;> simp [h, edge]
  have hc : (𝔼 c, ((limited (E := E) M x c).card : ℚ)) = 1 / 2 := by
    rw [← Cut.edge_half he (parity x)]
    apply expect_congr rfl
    intro c _
    simp only [limited, hh, ↓reduceIte]
    split <;> simp
  rw [hc]
  linarith only [show (3 : ℚ) ≤ (M.group x).card by exact_mod_cast hh]

end ShortStars

include h in
theorem ShortSpoke.shortLong_local (B : C.ShortSpoke S f e a r i) (selected : Prop) :
    Cut.Reads 9 (C.shortLong f e a r true selected) := by
  classical
  have ht := (trace_local G (C.longObligations f r)).mono
    (show (C.longObligations f r).card * 3 ≤ 3 by have := B.long_unique h; omega)
  apply ((act_local e a).pair (Cut.Reads.same f) Prod.mk).by_two ht
  intro c t h₁ h₂
  obtain ⟨ha, hf⟩ := Prod.mk.inj h₁
  have he : C.urgent f e a r c ↔ C.urgent f e a r t := by
    refine exists_congr fun b => exists_congr fun s => and_congr_right fun hs => ?_
    have hm : ({f, b, s} : Finset _) ∈ triangles G := by
      rcases B.long_form h hs with ⟨_, _, H⟩|⟨_, _, _, H, _⟩ <;> exact H
    have hb := faces_same hm (congrFun h₂ ⟨_, hs⟩) b (by simp)
    rw [ha]
    simp only [act, Simultaneous, hf, hb]
  simp [shortLong, crossing, ha, hf, he]

end
end Tuza.ColorPlan
