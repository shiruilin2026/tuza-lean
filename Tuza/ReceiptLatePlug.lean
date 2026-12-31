import Tuza.ReceiptLateClients

/-! # Inserting the late tickets by their unique regular-index labels -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)
open Credits.Priority (key wins_pair)
variable (K : C.BlockKit) {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (Y : C.ScarceTable)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}


variable (U' : Finset (Fin (singleCount F))) (R' : ∀ i, C.TicketSite (X.entry i))

variable {J : Type*} [Fintype J] (R19 : J → C.Short19Request)
variable {Z' : Finset (Edges V)} {m a : ℝ}

variable (E : Finset (Edges V)) (he : E ⊆ X.residual19.image X.entry)
include h hi he

theorem plug_late (Y : ∀ j : E, C.TicketSite j.val)
    (hY : ∀ i j, ((Y i).request j).role = .late ∧ ((Y i).request j).paired = false)
    (HF : X.Flat (X.outsiders (X.totalAfter21 E)) R') :
    ∃ Q : ∀ i, C.TicketSite (X.entry i),
      X.Flat (X.outsiders X.total19) Q ∧
      (∑ i ∈ X.outsiders X.total19, ((Q i).fee : ℝ)) =
        (∑ i ∈ X.outsiders (X.totalAfter21 E), ((R' i).fee : ℝ)) +
          ((∑ j : E, (Y j).fee : ℚ) : ℝ) ∧
      (∀ b c T, X.claimList (X.outsiders (X.totalAfter21 E)) R' b c T →
        X.claimList (X.outsiders X.total19) Q b c T) ∧
      ∀ b c T (j : E), (Y j).Due T b c → X.claimList (X.outsiders X.total19) Q b c T := by
  let Q (i) := if hx : X.entry i ∈ E then Y ⟨X.entry i,hx⟩ else R' i
  have outside := X.residual_out19 h hi
  rw [X.otherAfter21] at HF ⊢
  refine ⟨Q,?_,?_,?_,?_⟩
  · intro i hu
    unfold Q
    by_cases hx : X.entry i ∈ E
    · rw [dite_eq_left hx]
      exact fun j => ⟨by rw [(hY ⟨_,hx⟩ j).1]; decide, (hY ⟨_,hx⟩ j).2⟩
    rw [dite_eq_right hx]
    exact HF i (mem_filter.mpr ⟨hu,hx⟩)
  · have ht := sum_filter_add_sum_filter_not (X.outsiders X.total19)
      (fun i => X.entry i ∈ E) (fun i => ((Q i).fee : ℝ))
    rw [← ht,add_comm,Rat.cast_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl ?_) ?_
    · intro i hu
      simp only [Q,dite_eq_right (mem_filter.mp hu).2]
    refine sum_bij (fun i hi => (⟨X.entry i,(mem_filter.mp hi).2⟩ : E))
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro i _ j _ h
      exact X.entry.injective (congrArg Subtype.val h)
    · rintro ⟨S,hS⟩ _
      obtain ⟨i,hu,rfl⟩ := mem_image.mp (he hS)
      exact ⟨i,mem_filter.mpr ⟨outside hu,hS⟩,rfl⟩
    intro i hu
    simp only [Q,dite_eq_left (mem_filter.mp hu).2]
  · rintro b c T (hh|⟨i,hu,hd⟩)
    · exact .inl hh
    refine .inr ⟨i,(mem_filter.mp hu).1,?_⟩
    simpa only [Q,dite_eq_right (mem_filter.mp hu).2] using hd
  rintro b c T ⟨S,hS⟩ hd
  obtain ⟨i,hu,rfl⟩ := mem_image.mp (he hS)
  refine .inr ⟨i,outside hu,?_⟩
  simpa only [Q,dite_eq_left hS] using hd

end
end Tuza.ColorPlan.RegularIndex

