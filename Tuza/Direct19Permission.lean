import Tuza.Direct19Sends

/-! ## §19. Permission on the common coordinate, after pairing -/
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

variable {m₁ : Mode} {w : JointDraw V} {s : Coin V} {N : Edges V → Tuza.Requests.Neighbor}

theorem firstRule_eq (L : Groups X) (i : L.gz) (N : Tuza.Requests.Neighbor) :
    (L.front i).L L.batch.requests N =
      if (L.front i).solo = false ∧ (L.front i).firstT ∉ L.batch.requests
      then some ((L.leftMode i).rule N) else none := by
  unfold Front.L firstRule Front.x Front.y leftMode
  cases (L.front i).solo <;>
    by_cases hx : (L.front i).firstT ∈ L.batch.requests <;>
    by_cases hy : (L.front i).secondT ∈ L.batch.requests <;>
    simp [hx,hy,Mode.rule]

theorem secondRule_eq (L : Groups X) (i : L.gz) (N : Tuza.Requests.Neighbor) :
    (L.front i).R L.batch.requests N =
      if (L.front i).secondT ∉ L.batch.requests
      then some ((L.rightMode i).rule N) else none := by
  unfold Front.R secondRule Front.x Front.y rightMode
  cases (L.front i).solo <;>
    by_cases hx : (L.front i).firstT ∈ L.batch.requests <;>
    by_cases hy : (L.front i).secondT ∈ L.batch.requests <;>
    simp [hx,hy,Mode.rule]

theorem who_missed (H : L.missed19 O N w s b S T) :
    (∃ i : L.other, i.val = S ∧ O i w s b T) ∨
    (∃ m : Mode, L.Sends S T m ∧ ¬ (m.rule (N T)).policy.granted b (s T)) := by
  rcases H with H|⟨i,rfl,hi,rfl,hn⟩|⟨i,rfl,hn⟩
  · exact .inl H
  · exact .inr ⟨_,.prime i hi,hn⟩
  right
  rcases hn with ⟨rfl,hn⟩|⟨rfl,hn⟩
  · rw [firstRule_eq] at hn
    split at hn
    · rename_i hh
      exact ⟨_,.left i hh.1 hh.2,hn⟩
    exact (hn trivial).elim
  rw [secondRule_eq] at hn
  split at hn
  · rename_i hh
    exact ⟨_,.right i hh,hn⟩
  exact (hn trivial).elim

def sent (L : Groups X) (T : Edges V) := ∃ S m, L.Sends S T m
def how (L : Groups X) (T : Edges V) : Mode :=
  if ht : L.sent T then Classical.choose (Classical.choose_spec ht) else .usual
def grant (L : Groups X) (N : Edges V → Tuza.Requests.Neighbor) (T : Edges V) : ℚ :=
  if L.sent T then ((L.how T).rule (N T)).transfer else 0

theorem Sends.how_eq (h : IsOptimal (triangles G) F) (H : L.Sends S T m₁) : L.how T = m₁ := by
  have ht : L.sent T := ⟨_,_,H⟩
  rw [how,dite_eq_left ht]
  exact (Sends.unique h (Classical.choose_spec (Classical.choose_spec ht)) H).2

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
