import Tuza.CycleLists

/-! # Tip choices with one or two fixed positions on a six-cycle -/
namespace Tuza.ColorPlan
variable {X : Type*} {p q r s t u : X → Prop} {a b : X}

theorem left_three_gap (hp : Three p) (hq : Two q) (a b : X) :
    ∃ x y, p x ∧ q y ∧ a ≠ x ∧ x ≠ y ∧ y ≠ b := by
  obtain ⟨y,hy,hyb⟩ := hq.avoid b
  obtain ⟨x,hx,hxa,hxy⟩ := hp.avoid a y
  exact ⟨x,y,hx,hy,hxa.symm,hxy,hyb⟩

theorem two_vertex_gap (hp : Two p) (hq : Two q) (hk : Three p ∨ Three q) (a b : X) :
    ∃ x y, p x ∧ q y ∧ a ≠ x ∧ x ≠ y ∧ y ≠ b := by
  rcases hk with h|h
  · exact left_three_gap h hq a b
  obtain ⟨y,x,hy,hx,hby,hyx,hxa⟩ := left_three_gap h hp b a
  exact ⟨x,y,hx,hy,hxa.symm,hyx.symm,hby.symm⟩

/-- Complete the first pair once the remaining four positions are
filled. The endpoints of the path need not differ. -/
theorem handle_gap (hp : Two p) (hq : Two q) (hk : Three p ∨ Three q)
    (hl : PathFour r s t u) : CycleSix p q r s t u := by
  obtain ⟨c,d,e,f,hc,hd,he,hf,hcd,hde,hef⟩ := hl
  obtain ⟨a,b,ha,hb,hfa,hab,hbc⟩ := two_vertex_gap hp hq hk f c
  exact ⟨a,b,c,d,e,f,ha,hb,hc,hd,he,hf,hab,hbc,hcd,hde,hef,hfa⟩

theorem short_path (hp : ∃ a, p a) (hq : Two q) (hr : Two r) (hs : Two s) :
    PathFour p q r s := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb,hba⟩ := hq.avoid a
  obtain ⟨c,hc,hcb⟩ := hr.avoid b
  obtain ⟨d,hd,hdc⟩ := hs.avoid c
  exact ⟨a,b,c,d,ha,hb,hc,hd,hba.symm,hcb.symm,hdc.symm⟩

theorem inner_short_path (hp : Two p) (hq : ∃ b, q b) (hr : Two r) (hs : Two s) :
    PathFour p q r s := by
  obtain ⟨b,hb⟩ := hq
  obtain ⟨a,ha,hab⟩ := hp.avoid b
  obtain ⟨c,hc,hcb⟩ := hr.avoid b
  obtain ⟨d,hd,hdc⟩ := hs.avoid c
  exact ⟨a,b,c,d,ha,hb,hc,hd,hab,hcb.symm,hdc.symm⟩

theorem PathFour.flip (h : PathFour p q r s) : PathFour s r q p := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hbc,hcd⟩ := h
  exact ⟨d,c,b,a,hd,hc,hb,ha,hcd.symm,hbc.symm,hab.symm⟩

def WeakPair (p q : X → Prop) : Prop :=
  ((∃ x, p x) ∧ Two q) ∨ (Two p ∧ ∃ y, q y)

theorem WeakPair.swap (h : WeakPair p q) : WeakPair q p := by
  rcases h with h|h
  · exact .inr h.symm
  · exact .inl h.symm

theorem WeakPair.path (h : WeakPair p q) (hr : Two r) (hs : Two s) : PathFour p q r s := by
  rcases h with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact short_path hp hq hr hs
  · exact inner_short_path hp hq hr hs

theorem WeakPair.close (h : WeakPair p q) (hr : Two r) (hs : Two s) : PathFour r s p q :=
  (h.swap.path hs hr).flip

end Tuza.ColorPlan
