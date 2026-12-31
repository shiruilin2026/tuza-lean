import Tuza.ListSizes

/-!
# Choosing tips on four demands and a six-cycle (§5)

Lists are predicates on an arbitrary type of tips. A fan's prescribed
short tip is represented by a singleton list. Only inequalities between
consecutive tips are considered here.

A gap of two demands between fixed tips u and v has just one possible
obstruction when both lists have size at least two. The lists would
have to be {u,w} and {v,w} for some common w. The cycle theorem below
characterizes feasibility exactly in terms of these gaps and adjacent
fixed tips.
-/

namespace Tuza.ColorPlan

variable {X : Type*} {p q r s t u : X → Prop}

/-- The four demands are consecutive on a path. -/
abbrev PathFour (p q r s : X → Prop) : Prop :=
  ∃ a b c d, p a ∧ q b ∧ r c ∧ s d ∧ a ≠ b ∧ b ≠ c ∧ c ≠ d

/-- The first and last demands are also consecutive on the cycle. -/
abbrev CycleSix (p q r s t u : X → Prop) : Prop :=
  ∃ a b c d e f, p a ∧ q b ∧ r c ∧ s d ∧ t e ∧ u f ∧
    a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ e ∧ e ≠ f ∧ f ≠ a

theorem path_four (hp : Two p) (hq : Two q) (hr : Two r) (hs : Two s) :
    PathFour p q r s := by
  obtain ⟨a,_,ha,_⟩ := hp
  obtain ⟨b,hb,hba⟩ := hq.avoid a
  obtain ⟨c,hc,hcb⟩ := hr.avoid b
  obtain ⟨d,hd,hdc⟩ := hs.avoid c
  exact ⟨a,b,c,d,ha,hb,hc,hd,hba.symm,hcb.symm,hdc.symm⟩

theorem CycleSix.rotate (h : CycleSix p q r s t u) : CycleSix q r s t u p := by
  obtain ⟨a,b,c,d,e,f,ha,hb,hc,hd,he,hf,hab,hbc,hcd,hde,hef,hfa⟩ := h
  exact ⟨b,c,d,e,f,a,hb,hc,hd,he,hf,ha,hbc,hcd,hde,hef,hfa,hab⟩

theorem CycleSix.reverse (h : CycleSix p q r s t u) : CycleSix u t s r q p := by
  obtain ⟨a,b,c,d,e,f,ha,hb,hc,hd,he,hf,hab,hbc,hcd,hde,hef,hfa⟩ := h
  exact ⟨f,e,d,c,b,a,hf,he,hd,hc,hb,ha,hef.symm,hde.symm,hcd.symm,hbc.symm,hab.symm,hfa.symm⟩

/-- Without a solution, the first list is contained in the last.
Otherwise start outside the last list and proceed around the path. -/
private theorem forced_subset (hn : ¬CycleSix p q r s t u) (hq : Two q) (hr : Two r)
    (hs : Two s) (ht : Two t) (hu : Two u) {a : X} (ha : p a) : u a := by
  by_contra hua
  obtain ⟨b,hb,hba⟩ := hq.avoid a
  obtain ⟨c,hc,hcb⟩ := hr.avoid b
  obtain ⟨d,hd,hdc⟩ := hs.avoid c
  obtain ⟨e,he,hed⟩ := ht.avoid d
  obtain ⟨f,hf,hfe⟩ := hu.avoid e
  exact hn ⟨a,b,c,d,e,f,ha,hb,hc,hd,he,hf,hba.symm,hcb.symm,hdc.symm,hed.symm,
    hfe.symm,fun heq => hua (heq ▸ hf)⟩

/-- Six lists of size at least two always admit a choice. If all six
contain the same two tips they can simply alternate. -/
theorem cycle_six (hp : Two p) (hq : Two q) (hr : Two r) (hs : Two s) (ht : Two t)
    (hu : Two u) : CycleSix p q r s t u := by
  by_contra hn
  have h₅ : ¬CycleSix u p q r s t := fun h => hn h.rotate
  have h₄ : ¬CycleSix t u p q r s := fun h => h₅ h.rotate
  have h₃ : ¬CycleSix s t u p q r := fun h => h₄ h.rotate
  have h₂ : ¬CycleSix r s t u p q := fun h => h₃ h.rotate
  have hall {x} (hx : p x) : u x ∧ t x ∧ s x ∧ r x ∧ q x := by
    have hux := forced_subset hn hq hr hs ht hu hx
    have htx := forced_subset h₅ hp hq hr hs ht hux
    have hsx := forced_subset h₄ hu hp hq hr hs htx
    have hrx := forced_subset h₃ ht hu hp hq hr hsx
    exact ⟨hux,htx,hsx,hrx,forced_subset h₂ hs ht hu hp hq hrx⟩
  obtain ⟨a,b,ha,hb,hab⟩ := hp
  obtain ⟨_,hta,_,hra,_⟩ := hall ha
  obtain ⟨hub,_,hsb,_,hqb⟩ := hall hb
  exact hn ⟨a,b,a,b,a,b,ha,hqb,hra,hsb,hta,hub,hab,hab.symm,hab,hab.symm,hab,hab.symm⟩

/-- A fixed short demand is restricted to its prescribed tip. -/
def FixedTip (p : X → Prop) (x : X) : Prop := ∀ y, p y ↔ y = x

/-- Ordinary demands each have two choices. A fan fixes one tip and
has at least three choices on its companion demand. -/
inductive ListPair (p q : X → Prop) : Prop
  | ordinary (hp : Two p) (hq : Two q)
  | shortFirst {a} (ha : FixedTip p a) (hq : Three q)
  | shortLast {b} (hp : Three p) (hb : FixedTip q b)

/-- Neighboring prescribed tips have to differ. -/
def AdjacentTips (p q : X → Prop) : Prop :=
  ∀ a b, FixedTip p a → FixedTip q b → a ≠ b

/-- The exact obstruction for the two intervening lists. -/
def Pinched (q r : X → Prop) (a d : X) : Prop :=
  ∃ w, (∀ x, q x ↔ x = a ∨ x = w) ∧ (∀ x, r x ↔ x = d ∨ x = w)

/-- When the boundary tips are fixed, the middle lists do not force a
common third tip. -/
def ClearGap (p q r s : X → Prop) : Prop :=
  ∀ a d, FixedTip p a → FixedTip s d → ¬Pinched q r a d

/-- Two choices for each middle demand suffice unless removing the
respective boundary tips leaves two identical singleton lists. -/
theorem gap_two (hq : Two q) (hr : Two r) {a d : X} :
    (∃ b c, q b ∧ r c ∧ a ≠ b ∧ b ≠ c ∧ c ≠ d) ↔ ¬Pinched q r a d := by
  constructor
  · rintro ⟨b,c,hb,hc,hab,hbc,hcd⟩ ⟨w,hw,hw'⟩
    exact hbc ((((hw _).mp hb).resolve_left hab.symm).trans
      (((hw' _).mp hc).resolve_left hcd).symm)
  intro hn
  by_contra! hfail
  obtain ⟨b,hb,hba⟩ := hq.avoid a
  obtain ⟨c,hc,hcd⟩ := hr.avoid d
  have same {x y} (hx : q x) (hy : r y) (hxa : x ≠ a) (hyd : y ≠ d) : x = y := by
    by_contra hxy
    exact hyd (hfail x y hx hy hxa.symm hxy)
  obtain rfl := same hb hc hba hcd
  obtain ⟨v,hv,hvb⟩ := hq.avoid b
  obtain ⟨w,hw,hwb⟩ := hr.avoid b
  have hva : v = a := by_contra fun h => hvb (same hv hc h hcd)
  have hwd : w = d := by_contra fun h => hwb (same hb hw hba h).symm
  apply hn
  refine ⟨b,fun x => ⟨fun hx => or_iff_not_imp_left.mpr fun hn => same hx hc hn hcd,?_⟩,
    fun x => ⟨fun hx => or_iff_not_imp_left.mpr fun hn => (same hb hx hba hn).symm,?_⟩⟩
  · rintro (rfl | rfl)
    · exact hva ▸ hv
    · exact hb
  · rintro (rfl | rfl)
    · exact hwd ▸ hw
    · exact hc

/-- A third tip on either list suffices in every two-demand gap. -/
theorem clearGap_of_three (h : Three q ∨ Three r) : ClearGap p q r s := by
  rintro a d _ _ ⟨w,hq,hr⟩
  rcases h with h|h
  · obtain ⟨x,hx,hxa,hxw⟩ := h.avoid a w
    exact hxw (((hq _).mp hx).resolve_left hxa)
  · obtain ⟨x,hx,hxd,hxw⟩ := h.avoid d w
    exact hxw (((hr _).mp hx).resolve_left hxd)

theorem Two.not_fixed (h : Two p) (a : X) : ¬FixedTip p a := by
  obtain ⟨b,hb,hba⟩ := h.avoid a
  exact fun hf => hba ((hf b).mp hb)

theorem adjacentTips_of_two (h : Two p ∨ Two q) : AdjacentTips p q := by
  intro a b ha hb
  exact False.elim (h.elim (fun hp => hp.not_fixed a ha) (fun hq => hq.not_fixed b hb))

theorem clearGap_of_free_end (h : Two p ∨ Two s) : ClearGap p q r s := by
  intro a d ha hd
  exact False.elim (h.elim (fun hp => hp.not_fixed a ha) (fun hs => hs.not_fixed d hd))

/-- In the size-two case it suffices to rule out a shared remaining
tip after the respective boundary tips occur in the two lists. -/
theorem clearGap_of_no_shared (hq : Two q) (hr : Two r)
    (hn : ∀ a d, FixedTip p a → FixedTip s d → q a → r d →
      ∀ w, q w → r w → w ≠ a → w ≠ d → False) :
    ClearGap p q r s := by
  rintro a d ha hd ⟨w,hw,hw'⟩
  obtain ⟨b,hb,hba⟩ := hq.avoid a
  obtain ⟨c,hc,hcd⟩ := hr.avoid d
  have hbw := ((hw b).mp hb).resolve_left hba
  have hcw := ((hw' c).mp hc).resolve_left hcd
  exact hn a d ha hd ((hw a).mpr (.inl rfl)) ((hw' d).mpr (.inl rfl)) w
    (hbw ▸ hb) (hcw ▸ hc) (hbw ▸ hba) (hcw ▸ hcd)

/- Restrict each end of a pair to choices that still allow a choice on
its companion. On a fan, the restricted lists are then disjoint. -/
private def EndChoice (p q : X → Prop) (a : X) : Prop :=
  p a ∧ ∃ b, q b ∧ a ≠ b

private def SeparatedEnds (p q : X → Prop) : Prop :=
  ∀ ⦃a b⦄, EndChoice p q a → EndChoice q p b → a ≠ b

private theorem ordinary_ends (hp : Two p) (hq : Two q) : Two (EndChoice p q) := by
  obtain ⟨a,b,ha,hb,hab⟩ := hp
  obtain ⟨c,hc,hca⟩ := hq.avoid a
  obtain ⟨d,hd,hdb⟩ := hq.avoid b
  exact ⟨a,b,⟨ha,c,hc,hca.symm⟩,⟨hb,d,hd,hdb.symm⟩,hab⟩

private theorem long_ends (hp : Three p) {b} (hb : FixedTip q b) :
    Two (EndChoice p q) := by
  obtain ⟨x,hx,hxb,_⟩ := hp.avoid b b
  obtain ⟨y,hy,hyb,hyx⟩ := hp.avoid b x
  have hq := (hb b).mpr rfl
  exact ⟨x,y,⟨hx,b,hq,hxb⟩,⟨hy,b,hq,hyb⟩,hyx.symm⟩

private theorem ListPair.options (h : ListPair p q) :
    Two (EndChoice p q) ∨ ∃ a, FixedTip p a ∧ EndChoice p q a := by
  rcases h with ⟨hp,hq⟩|@⟨a,ha,hq⟩|⟨hp,hb⟩
  · exact .inl (ordinary_ends hp hq)
  · obtain ⟨b,hb,hba,_⟩ := hq.avoid a a
    exact .inr ⟨a,ha,(ha a).mpr rfl,b,hb,hba.symm⟩
  · exact .inl (long_ends hp hb)

private theorem ListPair.available (h : ListPair p q) : ∃ a, EndChoice p q a := by
  rcases h.options with ⟨a,_,ha,_⟩|⟨a,_,ha⟩ <;> exact ⟨a,ha⟩

private theorem ListPair.large_end (h : ListPair p q) :
    Two (EndChoice p q) ∨ Two (EndChoice q p) := by
  rcases h with ⟨hp,hq⟩|⟨ha,hq⟩|⟨hp,hb⟩
  · exact .inl (ordinary_ends hp hq)
  · exact .inr (long_ends hq ha)
  · exact .inl (long_ends hp hb)

private theorem ListPair.split (h : ListPair p q) : (Two p ∧ Two q) ∨ SeparatedEnds p q := by
  rcases h with ⟨hp,hq⟩|⟨ha,hq⟩|⟨hp,hb⟩
  · exact .inl ⟨hp,hq⟩
  · right
    rintro a b ⟨hap,_⟩ ⟨_,x,hx,hbx⟩
    have hax := ((ha _).mp hap).trans ((ha _).mp hx).symm
    exact hax.symm ▸ hbx.symm
  · right
    rintro a b ⟨_,y,hy,hay⟩ ⟨hbq,_⟩
    have hby := ((hb _).mp hbq).trans ((hb _).mp hy).symm
    exact hby.symm ▸ hay

theorem ListPair.swap (h : ListPair p q) : ListPair q p := by
  rcases h with ⟨hp,hq⟩|⟨ha,hq⟩|⟨hp,hb⟩
  · exact .ordinary hq hp
  · exact .shortLast hq ha
  · exact .shortFirst hb hp

private theorem choose_join (hp : ListPair p q) (hr : ListPair r s) (hadj : AdjacentTips q r) :
    ∃ b c, EndChoice q p b ∧ EndChoice r s c ∧ b ≠ c := by
  rcases hp.swap.options with hq | ⟨b,hb,hb'⟩
  · obtain ⟨c,hc⟩ := hr.available
    obtain ⟨b,hb,hbc⟩ := hq.avoid c
    exact ⟨b,c,hb,hc,hbc⟩
  rcases hr.options with hr | ⟨c,hc,hc'⟩
  · obtain ⟨c,hc,hcb⟩ := hr.avoid b
    exact ⟨b,c,hb',hc,hcb.symm⟩
  exact ⟨b,c,hb',hc',hadj b c hb hc⟩

/-- Two ordinary or fan pairs on a path, in either order. -/
theorem path_four_pairs (hp : ListPair p q) (hr : ListPair r s) (hadj : AdjacentTips q r) :
    PathFour p q r s := by
  obtain ⟨b,c,⟨hb,a,ha,hba⟩,⟨hc,d,hd,hcd⟩,hbc⟩ := choose_join hp hr hadj
  exact ⟨a,b,c,d,ha,hb,hc,hd,hba.symm,hbc,hcd⟩

private theorem choose_gap (hp : ListPair p t) (hs : ListPair s u)
    (hq : Two q) (hr : Two r) (hgap : ClearGap p q r s) :
    PathFour (EndChoice p t) q r (EndChoice s u) := by
  rcases hp.options with hp | ⟨a,hfix,hpa⟩
  · obtain ⟨d,hd⟩ := hs.available
    obtain ⟨c,hc,hcd⟩ := hr.avoid d
    obtain ⟨b,hb,hbc⟩ := hq.avoid c
    obtain ⟨a,ha,hab⟩ := hp.avoid b
    exact ⟨a,b,c,d,ha,hb,hc,hd,hab,hbc,hcd⟩
  rcases hs.options with hs | ⟨d,hfix',hsd⟩
  · obtain ⟨b,hb,hba⟩ := hq.avoid a
    obtain ⟨c,hc,hcb⟩ := hr.avoid b
    obtain ⟨d,hd,hdc⟩ := hs.avoid c
    exact ⟨a,b,c,d,hpa,hb,hc,hd,hba.symm,hcb.symm,hdc.symm⟩
  obtain ⟨b,c,hb,hc,hab,hbc,hcd⟩ := (gap_two hq hr).mpr (hgap a d hfix hfix')
  exact ⟨a,b,c,d,hpa,hb,hc,hsd,hab,hbc,hcd⟩

/-- With one fan choose around the cycle from the fixed end. Its long
list still has at least two options after excluding the fixed tip. -/
private theorem one_fan (hp : ListPair p q) (hsep : SeparatedEnds p q) (hr : Two r)
    (hs : Two s) (ht : Two t) (hu : Two u) : CycleSix p q r s t u := by
  rcases hp.large_end with h|h
  · obtain ⟨b,hb⟩ := hp.swap.available
    obtain ⟨c,hc,hcb⟩ := hr.avoid b
    obtain ⟨d,hd,hdc⟩ := hs.avoid c
    obtain ⟨e,he,hed⟩ := ht.avoid d
    obtain ⟨f,hf,hfe⟩ := hu.avoid e
    obtain ⟨a,ha,haf⟩ := h.avoid f
    exact ⟨a,b,c,d,e,f,ha.1,hb.1,hc,hd,he,hf,hsep ha hb,hcb.symm,hdc.symm,hed.symm,
      hfe.symm,haf.symm⟩
  · obtain ⟨a,ha⟩ := hp.available
    obtain ⟨f,hf,hfa⟩ := hu.avoid a
    obtain ⟨e,he,hef⟩ := ht.avoid f
    obtain ⟨d,hd,hde⟩ := hs.avoid e
    obtain ⟨c,hc,hcd⟩ := hr.avoid d
    obtain ⟨b,hb,hbc⟩ := h.avoid c
    exact ⟨a,b,c,d,e,f,ha.1,hb.1,hc,hd,he,hf,hsep ha hb,hbc,hcd,hde,hef,hfa⟩

/-- Two fans leave one adjacent pair of endpoints and one gap of
length two. Only the latter can require a larger list. -/
private theorem two_fans (hp : ListPair p q) (hr : ListPair r s)
    (hsep : SeparatedEnds p q) (hsep' : SeparatedEnds r s) (ht : Two t) (hu : Two u)
    (hadj : AdjacentTips q r) (hgap : ClearGap s t u p) : CycleSix p q r s t u := by
  obtain ⟨b,c,hb,hc,hbc⟩ := choose_join hp hr hadj
  obtain ⟨d,e,f,a,hd,he,hf,ha,hde,hef,hfa⟩ := choose_gap hr.swap hp ht hu hgap
  exact ⟨a,b,c,d,e,f,ha.1,hb.1,hc.1,hd.1,he,hf,hsep ha hb,hbc,hsep' hc hd,hde,hef,hfa⟩

private theorem three_fans (hp : ListPair p q) (hr : ListPair r s) (ht : ListPair t u)
    (hsep : SeparatedEnds p q) (hsep' : SeparatedEnds r s) (hsep'' : SeparatedEnds t u)
    (hqr : AdjacentTips q r) (hst : AdjacentTips s t) (hup : AdjacentTips u p) :
    CycleSix p q r s t u := by
  obtain ⟨b,c,hb,hc,hbc⟩ := choose_join hp hr hqr
  obtain ⟨d,e,hd,he,hde⟩ := choose_join hr ht hst
  obtain ⟨f,a,hf,ha,hfa⟩ := choose_join ht hp hup
  exact ⟨a,b,c,d,e,f,ha.1,hb.1,hc.1,hd.1,he.1,hf.1,
    hsep ha hb,hbc,hsep' hc hd,hde,hsep'' he hf,hfa⟩

/-- Ordinary and fan pairs can be oriented either way. A gap condition
is automatic except on the ordinary pair between two fixed short tips. -/
theorem cycle_six_pairs (hp : ListPair p q) (hr : ListPair r s) (ht : ListPair t u)
    (hqr : AdjacentTips q r) (hst : AdjacentTips s t) (hup : AdjacentTips u p)
    (hq : ClearGap q r s t) (hs : ClearGap s t u p) (hu : ClearGap u p q r) :
    CycleSix p q r s t u := by
  rcases hp.split with ⟨hp₀,hp₁⟩|hp'
    <;> rcases hr.split with ⟨hr₀,hr₁⟩|hr'
    <;> rcases ht.split with ⟨ht₀,ht₁⟩|ht'
  · exact cycle_six hp₀ hp₁ hr₀ hr₁ ht₀ ht₁
  · exact (one_fan ht ht' hp₀ hp₁ hr₀ hr₁).rotate.rotate
  · exact (one_fan hr hr' ht₀ ht₁ hp₀ hp₁).rotate.rotate.rotate.rotate
  · exact (two_fans hr ht hr' ht' hp₀ hp₁ hst hu).rotate.rotate.rotate.rotate
  · exact one_fan hp hp' hr₀ hr₁ ht₀ ht₁
  · exact (two_fans ht hp ht' hp' hr₀ hr₁ hup hq).rotate.rotate
  · exact two_fans hp hr hp' hr' ht₀ ht₁ hqr hs
  · exact three_fans hp hr ht hp' hr' ht' hqr hst hup

theorem PathFour.adjacent (h : PathFour p q r s) : AdjacentTips q r := by
  obtain ⟨_,b,c,_,_,hb,hc,_,_,hbc,_⟩ := h
  intro x y hx hy
  rw [← (hx b).mp hb,← (hy c).mp hc]
  exact hbc

theorem path_four_pairs_iff (hp : ListPair p q) (hr : ListPair r s) :
    PathFour p q r s ↔ AdjacentTips q r :=
  ⟨PathFour.adjacent,path_four_pairs hp hr⟩

theorem PathFour.clear (h : PathFour p q r s) : ClearGap p q r s := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hbc,hcd⟩ := h
  rintro x y hx hy ⟨w,hq,hr⟩
  have hbx : b ≠ x := ((hx _).mp ha) ▸ hab.symm
  have hcy : c ≠ y := ((hy _).mp hd) ▸ hcd
  exact hbc ((((hq _).mp hb).resolve_left hbx).trans (((hr _).mp hc).resolve_left hcy).symm)

theorem CycleSix.first_four (h : CycleSix p q r s t u) : PathFour p q r s := by
  obtain ⟨a,b,c,d,_,_,ha,hb,hc,hd,_,_,hab,hbc,hcd,_⟩ := h
  exact ⟨a,b,c,d,ha,hb,hc,hd,hab,hbc,hcd⟩

/-- This is an exact criterion. The two-demand gap cannot in general
be dropped even if all adjacent fixed tips differ. -/
theorem cycle_six_pairs_iff (hp : ListPair p q) (hr : ListPair r s) (ht : ListPair t u) :
    CycleSix p q r s t u ↔ AdjacentTips q r ∧ AdjacentTips s t ∧ AdjacentTips u p ∧
      ClearGap q r s t ∧ ClearGap s t u p ∧ ClearGap u p q r := by
  constructor
  · intro h
    have h' := h.rotate.rotate
    have h'' := h'.rotate.rotate
    exact ⟨h.first_four.adjacent,h'.first_four.adjacent,h''.first_four.adjacent,
      h.rotate.first_four.clear,h'.rotate.first_four.clear,h''.rotate.first_four.clear⟩
  · rintro ⟨hqr,hst,hup,hq,hs,hu⟩
    exact cycle_six_pairs hp hr ht hqr hst hup hq hs hu

end Tuza.ColorPlan
