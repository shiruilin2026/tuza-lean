import Tuza.Direct16Medium

/-! ## §16. The individual requests from D′, Z and G -/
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


open MultipleRow
namespace Stage16

def unique_key (X : C.RegularIndex) (T : Edges V) (j : Fin (singleCount F)) :=
  ∀ Z : Draft19.Batch.Link C, Z.source = X.entry j → Z.contact = T →
    ∀ k, C.BasicKey Z.other k → k = Z.red

theorem large_key (h : IsOptimal (triangles G) F)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r)
    (D : C.DraftDuty (X.entry i) {f,g,r} .large) :
    unique_key X {f,g,r} i' := by
  obtain ⟨e,he,ht,hq⟩ := D.duty.basic
  obtain ⟨_,_,_,_,_,hh⟩ := C.mem_basicTriangles.mp ht
  have heq : e = f := X.join_right h J.flip he (by rw [insert_comm,hh];simp)
  subst e
  have hu : ¬9 ≤ Offer.large.price := by norm_num [Offer.price,Offer.units]
  obtain ⟨_,_,_,_,s,A,_⟩ := (hq.resolve_left hu).resolve_right fun hn => by cases hn.1
  intro Z hs hT k hb
  obtain ⟨j,hj⟩ := (X.mem _).mp Z.joined.right
  let y : Ends X {f,g,r} :=
    ⟨i',j,Z.demand,Z.other,Z.red,by rw [←hs,hj]; exact Z.joined,hT.symm⟩
  let z : Ends X {f,g,r} := ⟨i,i',f,g,r,J,rfl⟩
  have hz : Z.other = f := congrArg Ends.g (y.unique z.flip h rfl)
  have hu := C.mem_basicKeys.mpr (Z.joined.flip.basic h.feasible)
  have hk := C.mem_basicKeys.mpr hb
  have he : C.basicKeys f = {s} := A.second
  rw [hz,he,mem_singleton] at hu hk
  exact hk.trans hu.symm

theorem portion_cost {n : ℕ} (hn : n ≤ 72) :
    chance16 (aboveAt T n).gate = 1 - (n : ℚ) / 72 := by
  change chance16 (subset16 T (fun t => n ≤ t.val)) = _
  rw [subset_mean16]
  simp only [←not_lt,bit_inverse,expect_sub_distrib,Fintype.expect_const,below hn]
  norm_num

variable {A : Port X i T} (d₀ : Mode) {n : ℕ}

theorem portion (hn : n ≤ 48) (hh : A.legal (aboveAt T n))
    (he : 43 < n → unique_key X T i') : A.short d₀ i' := by
  refine ⟨_,.individual n hn,hh,by simp,?_,?_,?_⟩
  · intro Z hs ht hE
    apply he _ Z hs ht
    simpa [needsE,hn] using hE
  · cases d₀ <;> norm_num [aboveAt,Mode.rule,Tuza.Requests.remaining,routine,restricted]
  intro w s
  cases d₀ <;> exact (le_or_gt n (s T).val)

theorem usual (hh : A.legal (aboveAt T 39)) : A.short d₀ i' :=
  portion d₀ (by decide) hh (by intro he; omega)

theorem quote_portion (hn : ¬X.ToRegular i T) (hu : n ≤ 48)
    (hc : 72 ≤ n + o.units) : (aboveAt T n).quote X i T o := by
  rw [Move.quote,portion_cost (by omega)]
  simp only [designationFee,hn,↓reduceIte,aboveAt,Offer.price]
  have hh : (72 : ℚ) ≤ n + (o.units : ℚ) := by exact_mod_cast hc
  linarith

theorem transfer_short {N : Tuza.Requests.Neighbor}
    (hn : N = .dispensable ∨ N = .longU)
    (hr : A.legal (received (routine N).transfer)) (hb : A.legal blank) :
    A.short d₀ i' := by
  have hn' : N ≠ .priorityC false := by rcases hn with rfl|rfl <;> decide
  have he : ¬needsE N := by rcases hn with rfl|rfl <;> simp [needsE]
  cases d₀ with
  | last =>
    refine ⟨_,N,hb,hn',fun _ _ _ hc => (he hc).elim,?_,?_⟩
    · rcases hn with rfl|rfl <;> norm_num [blank,Mode.rule,Tuza.Requests.remaining]
    intro w s
    right
    rcases hn with rfl|rfl <;> exact (s T).isLt
  | prime | usual =>
    all_goals
      refine ⟨_,N,hr,hn',fun _ _ _ hc => (he hc).elim,?_,fun _ _ => .inl trivial⟩
      rcases hn with rfl|rfl <;> norm_num [received,Mode.rule,routine,restricted]

theorem accept (hh : ∀ y : Move V, y.accepts (39/4) → A.legal y) : A.short d₀ i' :=
  transfer_short d₀ (.inl rfl) (hh _ (.inl le_rfl)) (hh _ (.inr ⟨rfl,fun _ _ => id⟩))

theorem quote_short (h : IsOptimal (triangles G) F)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r)
    (D : C.DraftDuty (X.entry i) {f,g,r} o)
    (H : Guard C (X.entry i) {f,g,r} o)
    (hn : ¬X.ToRegular i {f,g,r}) : (Port.quote o D H).short d₀ i' := by
  by_cases hL : o = .large
  · subst o
    exact portion d₀ (n := 48) (by decide)
      (quote_portion (o := .large) hn (by decide) (by decide)) (fun _ => large_key h J D)
  by_cases hD : o = .doubled
  · subst o
    exact portion d₀ (n := 42) (by decide)
      (quote_portion (o := .doubled) hn (by decide) (by decide)) (by intro hc; omega)
  exact usual d₀ (quote_portion (o := o) hn (by decide) (by
    cases o <;> first | contradiction | decide))

theorem exceptional_short (hn : ¬X.ToRegular i T) :
    (aboveAt T 39).exceptional X i T q := by
  refine .inl ⟨by simp [hn,aboveAt],?_⟩
  rw [portion_cost (by decide)]
  norm_num

end Stage16

theorem match19 (h : IsOptimal (triangles G) F) (_hi : C.DistinctInputs)
    {A : Port X i T} (_hl : i ∈ late X) (hl' : i' ∈ late X)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r)
    (he : T = {f,g,r}) (ha : A.active) (d : Mode) : A.short d i' := by
  subst T
  have hn := Stage16.outside h J hl'
  cases A with
  | closed => exact False.elim ha
  | quote o D H => exact Stage16.quote_short d h J D H hn
  | ask B _ _ =>
    apply Stage16.usual
    change (aboveAt {f,g,r} 39).ask B _
    unfold Move.ask
    exact B.short16 (n := 39) hn rfl (fun _ _ hh => hh) le_rfl
  | intake | spare => exact Stage16.accept d (fun _ hh => hh)
  | special => exact Stage16.usual d (Stage16.exceptional_short hn)
  | giant =>
    refine Stage16.transfer_short d (N := .longU) (.inr rfl) (.inl le_rfl) (.inr ⟨rfl,?_⟩)
    intro _ _ _ _ _ _ _ _ hh
    exact False.elim hh
  | double => exact Stage16.usual d ⟨rfl,.inr (fun _ _ hh => hh)⟩

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22

