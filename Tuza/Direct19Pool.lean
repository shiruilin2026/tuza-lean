import Tuza.Draft22Transfers
import Tuza.Draft18Lists
import Tuza.Draft19Select
import Tuza.Draft21Sheet

namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}

variable {E : Finset (Edges V)} {red : Edges V → Sym2 V}
    (A : ∀ i : E, Front C i.val (red i.val)) (D : Finset (Edges V))
    (N M : E → Tuza.Requests.Neighbor)

/-- Both ends use the same coordinate of the draw, indexed by the actual contact. -/
def open19 (i : E) (b : Bool) (s : Draw (Edges V)) (T : Edges V) :=
  (A i).residual D (N i) (M i) (A i).firstT (A i).secondT b s T

theorem origin19 {b : Bool} {s : Draw (Edges V)} {i : E} (hr : open19 A D N M i b s T) :
    T ∉ D ∧ ∃ U d p, C.PriorityJoin i.val U d p (red i.val) ∧ T = {d,p,red i.val} :=
  (A i).residual_info D (N i) (M i) hr

/-- The long tickets and the complement of each prescribed permission
are the only duties left outside the pooled purchases. -/
theorem contact_pool (h : IsOptimal (triangles G) F) :
    ∃ (Y : Draw (Edges V) → C.MarkBuy) (u : Draw (Edges V) → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 8 (2 * E.card)) ∧
      (𝔼 s, C.tallyWeight (u s)) + (∑ i, (A i).ticket.fee : ℚ) + outgoing A D N M ≤
        86 * E.card + ((∑ T ∈ D, dueFrom A D T : ℚ) : ℝ) ∧
      ∀ s (K : C.BlockKit) b σ c T, ¬K.secured b σ c T → Disjoint T (Y s b σ c) →
        ∀ i : E, ((A i).requested T → T ∉ D) ∧
        ∀ p q, C.Incidence i.val T p q →
          (A i).ticket.Due T b c ∨ open19 A D N M i b s T := by
  choose W v hl hp hc using fun i : E => (A i).row D (N i) (M i) h (A i).firstT (A i).secondT
  refine ⟨fun s => MarkBuy.pack fun i => W i s,fun s b σ c => ∑ i, v i s b σ c,?_,?_,?_⟩
  · intro s
    simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm] using
      (MarkBound.pack (Y := fun i => W i s) (u := fun i => v i s) (fun i => hl i s))
  · have hh := sum_le_sum (s := univ) fun i _ => hp i
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] at hh
    rw [←cancel_received A D]
    simp only [C.tally_sum,expect_sum_comm,outgoing,Rat.cast_sum]
    rw [mul_comm (86 : ℝ)]
    exact hh
  intro s K b σ c T hn hd i
  exact hc i s K b σ c T hn (hd.mono_right
    (subset_biUnion_of_mem (fun i => W i s b σ c) (mem_univ i)))

end
end Tuza.ColorPlan.Draft19
