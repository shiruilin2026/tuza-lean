import Tuza.Direct22Matches
import Tuza.Direct17Individual
import Tuza.Direct16Available

/-! ## §16. Matching the short and medium lists at all active late contacts -/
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


open Draft14 Draft14.Direct20 Draft19
namespace Groups
open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {q : ℚ} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {E : Finset (Fin (singleCount F))} {N : Edges V → Tuza.Requests.Neighbor}
    {W₀ : Wire X} {long : Fin (singleCount F) → Edges V → Prop}
    {v₀ : JointDraw V → Supply F}



open MultipleRow


namespace Stage16

theorem no_later (h : IsOptimal (triangles G) F) (hl' : i' ∈ early X)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r) :
    ¬contactLate X i e {f,g,r} := by
  rintro ⟨j,hj,p,t,H,he⟩
  let z : Ends X {f,g,r} := ⟨i,i',f,g,r,J,rfl⟩
  let y : Ends X {f,g,r} := ⟨i,j,e,p,t,H,he⟩
  have heq : i' = j := congrArg Ends.j (z.unique y h rfl)
  exact disjoint_left.mp (Direct15.Pair.separated (E := late X) (Subset.refl _))
    hl' (heq.symm ▸ hj)

end Stage16

/-- At long M the only compatible active ports are individual
designations with a full half available at the named demands. -/
theorem match14 (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {A : Port X i T} (_hl : i ∈ late X) (hl' : i' ∈ early X)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r) (he : T = {f,g,r})
    (ha : A.active) (H : C.AtM (X.entry i') g) : A.medium f g := by
  subst T
  let z : Ends X {f,g,r} := ⟨i,i',f,g,r,J,rfl⟩
  have hne : f ≠ g := z.diff h
  have hn : ¬X.ToRegular i {f,g,r} := z.noRegular h
    (X.further_outside (mem_filter.mp (early_out X hl')).1)
  refine ⟨wins f g,?_,rfl,fun _ _ hp => hp⟩
  cases A with
  | closed => exact False.elim ha
  | quote o D _ =>
    have hc := (rigid_or_nine h hi J D rfl).resolve_right (fun R => R.no_M h J.flip H)
    exact Stage16.quote_wins hn hne hc
  | ask B _ _ =>
    change (wins f g).ask B _
    unfold Move.ask
    exact B.compare_offer16 h J hn rfl (fun _ _ hp => hp)
  | intake B _ ht => exact ((B.rigid16 h hi J ht).no_M h J.flip H).elim
  | special => exact special_wins hn hne
  | spare hd _ => exact (H.guard h hi J.flip (by rwa [insert_comm])).elim
  | giant _ _ ht | double _ ht _ => exact (Stage16.no_later h hl' J ht).elim

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22

