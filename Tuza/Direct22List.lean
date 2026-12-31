import Tuza.Direct22Groups

/-! ## §22. All ticket sites and their fees on a single sheet -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {J : Type j} [Fintype J] {A : C.TicketSheet J} {D : A.Reserve}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
variable {h : IsOptimal (triangles G) F} {hi : C.DistinctInputs}
    {P : X.Plans} {D₀ : Direct20.Policy X} {L : Groups X} {R₀ : Direct20.Book D₀ h K P}
    {O : L.other → Omission V} {q : L.other → ℝ}

structure List22 (L : Groups X) (K : C.BlockKit)
    (O : L.other → Omission V) (q : L.other → ℝ) where
  row : ∀ i : L.other, Pay.{v,v} K i.val (O i) (q i)
  late : ∀ i : L.repeated, C.TicketSite i.val
  buy : C.MarkBuy
  u : C.MarkTally
  roles : ∀ i j, ((late i).request j).role = .late
  bound : C.MarkBound buy u 8 (3/2 * L.repeated.card)
  price : C.tallyWeight u + (∑ i, (late i).fee : ℚ) ≤ 86 * L.repeated.card
  cover : ∀ b σ c (i : L.repeated) T f k, C.Incidence i.val T f k →
      ¬ K.secured b σ c T → Disjoint T (buy b σ c) → (late i).Due T b c

theorem mkList (H : ∀ i : L.other, Nonempty (Pay.{v,v} K i.val (O i) (q i))) :
    Nonempty (List22 L K O q) := by
  obtain ⟨N,Y,y,hN,hY,hy,hc⟩ := L.joint
  exact ⟨⟨fun i => Classical.choice (H i),N,Y,y,fun i j => (hN i j).1,hY,hy,hc K⟩⟩

namespace List22
variable (B : List22 L K O q) (R₀ : Direct20.Book D₀ h K P)

def ticket (i : L.other) := (B.row i).site
def site : ∀ i : L.sites, C.TicketSite i.val :=
  splice (splice (splice R₀.tickets B.ticket) B.late) (fun i => (L.front i).ticket)

theorem stores : R₀.Stores (B.site R₀) :=
  R₀.add_right (R₀.add_right (R₀.add_right R₀.initial _) _) _

theorem nonePrime : ∀ i j, (((B.site R₀) i).request j).role ≠ .prime := by
  refine splice_all _ _ (p := fun N => N.role ≠ .prime) (splice_all _ _ (p := fun N =>
    N.role ≠ .prime) (splice_all _ _ (p := fun N => N.role ≠ .prime) ?_ ?_) ?_) ?_
  · intro i j
    rw [R₀.light]; decide
  · exact fun i => (B.row i).roles
  · intro i j
    rw [B.roles]; decide
  intro i j
  rw [((L.front i).late j).1]; decide

theorem fees :
    ((∑ i, (B.site R₀ i).fee : ℚ) : ℝ) = R₀.fees + ((∑ i, (B.row i).site.fee : ℚ) : ℝ) +
      ((∑ i, (B.late i).fee : ℚ) : ℝ) + ((∑ i, (L.front i).ticket.fee : ℚ) : ℝ) := by
  unfold site sites
  rw [splice_fees _ _ L.split₃,splice_fees _ _ L.split₂,splice_fees _ _ L.split₁,
    Rat.cast_add,Rat.cast_add,Rat.cast_add]; rfl

end List22
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
