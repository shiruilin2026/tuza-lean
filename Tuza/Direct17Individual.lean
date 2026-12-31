import Tuza.Direct22Active

/-! ## §17. Price of the exceptional R against an individual designation -/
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

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {E : Finset (Fin (singleCount F))} {N : Edges V → Tuza.Requests.Neighbor}
    {W₀ : Wire X} {long : Fin (singleCount F) → Edges V → Prop}
    {v₀ : JointDraw V → Supply F}

variable {u₀ : ℚ}

theorem Exceptional.nonneg (B : Exceptional C S f r u₀) : 0 ≤ u₀ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hp⟩ := B.exists_data
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [hp,ThirdGrowth.cap]
  split <;> norm_num

theorem Exceptional.not_rigid (h : IsOptimal (triangles G) F)
    (B : Exceptional C S f t u₀) (J : C.PriorityJoin S T f g t) : ¬C.DuoRigid S f t := by
  obtain ⟨_,_,_,_,_,_,_,A,H,_,_,_⟩ := B.exists_data
  intro hh
  have he := hh _ _ _ H.contact A.basic.1 (.inr ⟨_,H.call⟩)
  exact A.missed h (.inr (H.exterior A.basic.1).2) (he.symm ▸ (J.basic h.feasible).any)

theorem rigid_or_nine (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r)
    (A : C.DraftDuty (X.entry i) T o) (he : T = {f,g,r}) :
    9 ≤ o.price ∨ C.DuoRigid (X.entry i') g r := by
  let z : Ends X T := ⟨_,_,_,_,_,J,he⟩
  obtain ⟨e,p,t,U,he',hu⟩ := A.duty.contact h hi J.left J.right (J.common h.feasible).ne.symm
    z.flip.meet
  let y : Ends X T := ⟨_,_,_,_,_,U,he'⟩
  have hy := y.unique z h rfl
  change 9 ≤ o.price ∨ C.DuoRigid (X.entry i') z.g z.r
  rw [←hy]
  exact hu.imp_right fun hx => hx.2.2

theorem special_wins (hn : ¬X.ToRegular i T) (hne : f ≠ g) :
    (wins f g).exceptional X i T u₀ := by
  exact .inl ⟨by simp [wins,hn],(MultipleRow.compare_price16 hne.symm).le⟩

theorem deal17 (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {A : Port X i T} {B : Port X i' T} (hl : i ∈ late X) (hl' : i' ∈ late X)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r)
    (he : T = {f,g,r}) (hA : A.is17) (hb : B.active) (hn : ¬B.is15) (hm : ¬B.is16) :
    Deal A B := by
  subst T
  cases A with
  | special e t q D ht =>
    have hx : ({g,f,r} : Edges V) ∈ Direct17.special C e t := by rwa [insert_comm]
    obtain ⟨rfl,rfl⟩ := Stage16.special h J.flip D hx
    let z : Ends X {e,g,t} := ⟨_,_,_,_,_,J,rfl⟩
    have hne : e ≠ g := z.diff h
    have hu : ¬X.ToRegular i {e,g,t} := z.noRegular h (Direct15.Pair.late_index hl')
    have hv : ¬X.ToRegular i' {e,g,t} := z.flip.noRegular h (Direct15.Pair.late_index hl)
    cases B with
    | closed => exact False.elim hb
    | giant | double => exact (hn trivial).elim
    | intake | ask => exact (hm trivial).elim
    | special =>
      exact Stage16.compare hne (special_wins hu hne) (special_wins hv hne.symm)
    | spare hd _ =>
      obtain ⟨_,_,_,_,_,_,_,H,U,Z,ho,_⟩ := D.exists_data
      exact ((H.shared_R h hi U Z (J.common h.feasible) ho).geometry.required hd).elim
    | quote _ H _ =>
      have hp := (rigid_or_nine h hi J.flip H (insert_comm ..)).resolve_right (D.not_rigid h J)
      exact Stage16.compare hne (special_wins hu hne) (Stage16.quote_wins hv hne.symm hp)
  | _ => exact False.elim hA

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
