import Tuza.LocalKLabels
import Tuza.LocalFanGroup

/-! # A single group for Y and K, including simultaneous protection at K -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q n m : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) (K : C.BlockKit) {D E : Finset (Edges V)} {L M : GroupLaw V}
include h hi

theorem short_group_local (J : C.KLabels D) :
    X.LocalHeadGroup K P D (shortLaw C) (86 * D.card) 9 (2 * D.card) := by
  obtain ⟨M⟩ := J.group_exists
  obtain ⟨Y, Q, u, hl, hb, hc⟩ := J.pool_settles_local h hi M ∅ K X P
  obtain ⟨π, _, hp⟩ := exists_le_of_expect_le univ_nonempty hb
  refine ⟨Y π, Q π, u π, hl π, by simpa [KLabels.budget, mul_comm] using hp, ?_⟩
  intro b σ c S hs T e k I hn hd
  obtain ⟨hr, hq⟩ := hc π b σ c S hs T e k I hn hd
  obtain ⟨_, he, hb, ⟨m, j, E, _⟩, hnot, U, f, r, W, hT⟩ := id hr
  subst T b e
  have hh : shortLaw C S (J.long S) f r := ⟨_, _, _, _, _, E, hnot⟩
  refine ⟨rfl, U, f, r, W, rfl, hh, ?_, short_required h hi W hh, ?_⟩
  · intro hu
    have hu' := (hc π true σ c U hu _ f r (partner W h.feasible) hn hd).1
    exact J.no_conflict h M ∅ hr hu' W
  intro z hz
  subst U
  exact hq z f r W rfl

theorem book_group_local (long : Edges V → Sym2 V) (H : ∀ S ∈ D, C.AtY S (long S))
    (J : C.KLabels E) :
    X.LocalHeadGroup K P (D ∪ E) (fun S e f r => fanLaw C S e f r ∨ shortLaw C S e f r)
      (169/2 * D.card + 86 * E.card) 12 (D.card + 2 * E.card) := by
  refine X.merge_head_local h P K (X.fan_group_local h hi P K long H)
    (X.short_group_local h hi P K J) ?_
  rintro S T e f r W (Y : C.AtY S e) ⟨k, m, a, t, j, B, hn⟩
  apply hn
  rw [insert_comm]
  exact (Y.restrictions h hi W).2.2.2 _ _ _ _ B.toShortSpoke

end
end Tuza.ColorPlan.RegularIndex
