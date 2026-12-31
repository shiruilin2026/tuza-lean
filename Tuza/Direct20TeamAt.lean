import Tuza.Direct20TeamAccount

/-! ## §22. A missed priority contact can be owed only on heads -/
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
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups

namespace Registry
variable {L : Groups X} {w : JointDraw V} {s : Coin V}

namespace Team
variable (R : Registry L) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs) (P : X.Plans) (W₀ : Wire X)
    (v₀ : JointDraw V → Supply F) (long : Fin (singleCount F) → Edges V → Prop)
    (z : Call X T)


include z in
theorem owed (hd : (W₀.policy h).owed P v₀ long w s z.i T b) :
    b = true ∧ (W₀.policy h).refers P w z.i T ∧ ¬C.Dispensable (X.entry z.i) T := by
  rcases hd with hd|⟨_,j,hj,hn,hm,_⟩|⟨_,hn⟩
  · exact hd
  · exact False.elim (hn (z.source_unique h (mem_sdiff.mp hj).2 hm))
  let y : Ends X T := ⟨z.i,z.j,z.e,z.f,z.r,z.joined,z.eq⟩
  exact False.elim (hn ⟨z.j,X.further_outside (mem_filter.mp z.target).1,
    fun hh => (mem_sdiff.mp hh).2 z.target,(y.ne h).symm,z.f,z.r,y.right h,
    fun _ => .inr z.joined.outer⟩)

include h hi in
theorem meets {x : L.other → Move V} {N : Tuza.Requests.Neighbor} (hp : i ∉ R.paired)
    (hh : R.pending (fun a _ => x a) (fun _ => N) w s b i T) :
    ¬Disjoint T (X.entry i) := by
  rcases hh with ⟨hm,_⟩|⟨a,rfl,ha,_⟩|⟨m,hS,_⟩
  · exact False.elim (hp hm)
  · obtain ⟨y,hy⟩ := Port.ends h hi ha
    exact hy ▸ y.meet
  obtain ⟨y,hy⟩ := hS.ends h
  exact hy ▸ y.meet

include hi z in
theorem guards (hu : W₀.U = R.calls) (x : L.other → Move V)
    (H : ∀ a, Term h P W₀ ((R.row a).port T) (x a)) :
    R.Guards (fun a _ => x a) (fun _ => W₀.neighbor h T) h P W₀ v₀ long
      (fun _ => X.noRequests) T := by
  constructor
  · intro y hy hy' _ _ _ _ _ _
    exact y.ne h ((z.source_unique h (mem_sdiff.mp hy).2 y.meet).trans
      (z.source_unique h (mem_sdiff.mp hy').2 y.flip.meet).symm)
  intro i hl hpair _ w s b hpend hd
  have he : i = z.i := z.source_unique h (mem_sdiff.mp hl).2
    (meets R h hi hpair hpend)
  subst i
  obtain ⟨rfl,hm,hn⟩ := owed h P W₀ v₀ long z hd
  exfalso
  rcases hpend with ⟨h₀,_⟩|⟨a,h₀,ha,_,hx⟩|⟨m,hS,hg⟩
  · exact hpair h₀
  · exact hx (((H a).active ha).1 w s (h₀.symm ▸ hm) (h₀.symm ▸ hn))
  by_cases hh : m = .last
  · subst m
    exact hg (last_request h P W₀ z hm _)
  have ht : T ∈ W₀.U := by
    rw [hu,calls,mem_filter]
    exact ⟨mem_univ _,.inl ⟨⟨_,_,hS⟩,by rwa [hS.how_eq h]⟩,⟨z⟩⟩
  exact W₀.paid h z ht hm

end Team

theorem team_at (R : Registry L) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs) (P : X.Plans) (W₀ : Wire X)
    (v₀ : JointDraw V → Supply F) (long : Fin (singleCount F) → Edges V → Prop)
    (hu : W₀.U = R.calls) (z : Call X T) :
    ∃ x N Q, R.AtContact h P W₀ v₀ long T x N Q := by
  have hw (a : L.other) (ha : ((R.row a).port T).wants) : T ∈ W₀.U := by
    rw [hu,calls,mem_filter]
    exact ⟨mem_univ _,.inr ⟨a,ha⟩,⟨z⟩⟩
  choose x hx using fun a : L.other =>
    Team.term h hi P W₀ z ((R.row a).port T) (L.siteLate a) (hw a)
  exact ⟨x,W₀.neighbor h T,X.noRequests,fun a => (hx a).legal,
    Team.account R h P W₀ x hx,Team.guards R h hi P W₀ v₀ long z hu x hx,
    fun a ha => ((hx a).active ha).2,fun _ => ⟨rfl,fun a => (hx a).pos⟩,
    fun he => False.elim (he ⟨z⟩)⟩

end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
