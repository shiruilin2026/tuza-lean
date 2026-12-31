import Tuza.RegularOne

/-! # The five degree rows of Lemma 12.1

The numbers in the credit table are consequences of the full contact
graph and the capacities of the surviving choices. Multiple marks on
one demand belong to blocks paid on both branches.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Credits (Row Admissible)
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z u d : V} {i j : PageGroup (Sym2 V)}
    {S T U : Finset (Sym2 V)} {m r e f : Sym2 V}

def OneBook (C : ColorPlan G F) (e : Sym2 V) : Prop :=
  ∀ T U, C.BookContact e T → C.BookContact e U → T = U

def MarkedOnly (C : ColorPlan G F) (e : Sym2 V) : Prop :=
  ∀ T, C.BookContact e T → C.MarkedSpoke e T

def PaidMarks (C : ColorPlan G F) (e : Sym2 V) : Prop :=
  ∃ b ∈ C.B, (blockInputs G (F \ C.B) b).Nonempty ∧
    ∀ T, C.BookContact e T → ∃ r ∈ T, r ∈ C.marks ∩ C.zone b

/-- The exterior row tests at most one contact. This includes a lone
base contact, even if the base contact happens to use a mark. -/
inductive Risk (C : ColorPlan G F) (e : Sym2 V) : Row → Prop
  | plain (none : ∀ T, ¬C.BookContact e T) : Risk C e .plain
  | exterior (one : C.OneBook e) : Risk C e .exterior
  | marked (marks : C.MarkedOnly e) (whenMany : ¬C.OneBook e → C.PaidMarks e) :
      Risk C e .marked

theorem BookRows.risk_marked (L : C.BookRows x y z d i j) (h : IsOptimal (triangles G) F)
    (H : ¬ C.HasBasicSpoke s(x,z)) (hn : ∀ T, T ∉ C.baseTriangles s(x,z)) :
    C.Risk s(x,z) .marked := by
  have hm : C.MarkedOnly s(x,z) := by
    intro T ht
    obtain ⟨v,rfl,A⟩ := (L.spoke_iff h).mp (ht.resolve_left (hn T))
    exact (L.marked_iff h).mpr ⟨_,rfl,A,A.red.resolve_left (fun he => H ⟨_,A.basic he⟩)⟩
  refine .marked hm ?_
  intro hq
  unfold OneBook at hq
  push Not at hq
  obtain ⟨T,U,hT,hU,hne⟩ := hq
  obtain ⟨b,hb,hM,_,hi,_⟩ := L.two_marked_paid h (hm T hT) (hm U hU) hne
  refine ⟨_,hb,hi,?_⟩
  intro W hW
  obtain ⟨v,rfl,_,hv,hw⟩ := hM W hW
  exact ⟨_,by simp [tri],mem_inter.mpr ⟨hv,hw⟩⟩

namespace RegularIndex
variable {X : C.RegularIndex} {s : X.sites} {q : X.rows}

structure Rates (X : C.RegularIndex) (P : X.Plans) (s : X.sites)
    (e f : Sym2 V) (a b : Row) (K γ : ℚ) : Prop where
  shape : X.single s = {X.edge s,e,f}
  distinct : e ≠ f
  first : C.Risk e a
  second : C.Risk f b
  table : ∀ w : X.sites → Bool, Admissible a b K γ (X.degree s f w)
  degree : (∑ t ∈ X.neighbors s, P.p t) ≤ (K : ℝ) + 2 * (1 - P.p s)

def HasRates (X : C.RegularIndex) (P : X.Plans) (s : X.sites) : Prop :=
  ∃ e f a b K γ, X.Rates P s e f a b K γ

namespace Frame
variable (A : X.Frame q x y z d i j) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (P : X.Plans)
include A

theorem chart {a b : Row} {K γ : ℚ} (h₁ : C.Risk s(x,z) a) (h₂ : C.Risk s(y,z) b)
    (ht : ∀ w, Admissible a b K γ (X.degree (X.owner q) s(y,z) w))
    (hd : (∑ t ∈ X.neighbors (X.owner q), P.p t) ≤
      (K : ℝ) + 2 * (1 - P.p (X.owner q))) :
    X.HasRates P (X.owner q) := by
  refine ⟨_,_,_,_,_,_,?_,?_,h₁,h₂,ht,hd⟩
  · rw [A.site,A.edge,book_sides]
  have := tri_distinct A.books.choice.triangle
  rw [Ne,Sym2.eq_iff]
  grind only

include h

theorem base_rates (H : T ∈ C.baseTriangles s(x,z)) : X.HasRates P (X.owner q) := by
  obtain ⟨ht,hn,_⟩ := A.books.sole_base h H
  have hrate : C.Risk s(x,z) .exterior :=
    .exterior fun _ _ ha hb => (ht _ ha).trans (ht _ hb).symm
  exact A.chart P hrate (.plain hn) (fun _ => .exteriorBase)
    (P.degree_estimate _ _ (X.irreflexive _) (A.eight h H))

theorem marked_rates (ha : ¬ C.HasBasicSpoke s(x,z)) (hb : ¬ C.HasBasicSpoke s(y,z))
    (hx : ∀ T, T ∉ C.baseTriangles s(x,z)) (hy : ∀ T, T ∉ C.baseTriangles s(y,z))
    (hs : C.SpokeContact s(x,z) T) : X.HasRates P (X.owner q) := by
  obtain ⟨_,_,B⟩ := (A.books.spoke_iff h).mp hs
  exact A.chart P (A.books.risk_marked h ha hx) (A.books.swap.risk_marked h hb hy)
    (fun _ => .markedBook) (P.degree_estimate _ _ (X.irreflexive _) (A.ten h B))

theorem zero_rates (ha : ¬ C.HasBasicSpoke s(x,z)) (hb : ¬ C.HasBasicSpoke s(y,z)) :
    X.HasRates P (X.owner q) := by
  by_cases hx : ∃ T, T ∈ C.baseTriangles s(x,z)
  · exact A.base_rates h P hx.choose_spec
  by_cases hy : ∃ T, T ∈ C.baseTriangles s(y,z)
  · exact A.swap.base_rates h P hy.choose_spec
  push Not at hx hy
  by_cases hs : ∃ T, C.SpokeContact s(x,z) T
  · exact A.marked_rates h P ha hb hx hy hs.choose_spec
  by_cases ht : ∃ T, C.SpokeContact s(y,z) T
  · exact A.swap.marked_rates h P hb ha hy hx ht.choose_spec
  exact A.chart P (.plain fun T H => hs ⟨_,H.resolve_left (hx T)⟩)
    (.plain fun T H => ht ⟨_,H.resolve_left (hy T)⟩) (fun _ => .noBook)
    (P.degree_estimate _ _ (X.irreflexive _) (X.six_spokes h q))

include hinj

theorem one_rates (ha : C.HasBasicSpoke s(x,z)) (hb : ¬ C.HasBasicSpoke s(y,z)) :
    X.HasRates P (X.owner q) := by
  obtain ⟨⟨u,hu,ht,hn⟩,_⟩ := A.books.type_one_left h ha hb
  obtain ⟨v,_,B,he⟩ := (A.books.basic_iff h).mp hu
  have hrate : C.Risk s(x,z) .exterior :=
    .exterior fun _ _ ha hb => ((ht _).mp ha).trans ((ht _).mp hb).symm
  exact A.chart P hrate (.plain hn) (fun _ =>
    .typeOne ((card_filter_le _ _).trans (A.type_one_degree h B he hinj hb)))
    (P.degree_estimate _ _ (X.irreflexive _) (A.ten h B))

theorem rates : X.HasRates P (X.owner q) := by
  by_cases ha : C.HasBasicSpoke s(x,z)
  · by_cases hb : C.HasBasicSpoke s(y,z)
    · have ht : C.spokeType x y z = 2 := by simp [spokeType,ha,hb]
      obtain ⟨u,he,B,D,hx,hy⟩ := A.books.type_two h ht
      have h₁ : C.Risk s(x,z) .exterior :=
        .exterior fun _ _ ha hb => ((hx _).mp ha).trans ((hx _).mp hb).symm
      have h₂ : C.Risk s(y,z) .exterior :=
        .exterior fun _ _ ha hb => ((hy _).mp ha).trans ((hy _).mp hb).symm
      refine A.chart P h₁ h₂ (fun _ => .typeTwo) ?_
      have hdeg := A.type_two_bound h B D he P hinj
      push_cast
      linarith only [hdeg,(P.p_bounds (X.owner q)).2]
    exact A.one_rates h hinj P ha hb
  by_cases hb : C.HasBasicSpoke s(y,z)
  · exact A.swap.one_rates h hinj P hb ha
  exact A.zero_rates h P ha hb

end Frame

/-- Every site with positive enabling probability has a valid pair of rows
and the required capacitated degree bound. -/
theorem rates (X : C.RegularIndex) {s : X.sites} (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (P : X.Plans) (hp : 0 < P.p s) : X.HasRates P s := by
  obtain ⟨q,rfl,_⟩ := P.enabled_choice hp
  obtain ⟨_,_,_,_,_,_,A⟩ := X.frame h q
  exact A.rates h hinj P

end RegularIndex
end
end Tuza.ColorPlan
