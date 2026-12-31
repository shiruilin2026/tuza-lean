import Tuza.RetainedGeometry

/-! # At least two options remain in the long marked row (§9.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)}
    {e f g k r s t a b p q d l r' a' d' : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

/-- At most one of these three edges meets the demand e. -/
def RetainPattern (e t b s : Sym2 V) : Prop :=
  (Apart e t ∧ Apart e b) ∨ (Apart e t ∧ Apart e s) ∨ (Apart e b ∧ Apart e s)

include h in
theorem PriorityJoin.fixed_room (J : C.PriorityJoin S T f g t)
    (B : C.SideContact T g k b s) (X : C.NoBasicOff S f)
    (hs : s ∉ extended G F) (hst : s ≠ t) (he : e ∈ S) (hef : e ≠ f) :
    RetainPattern e t b s := by
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  obtain ⟨m,n,c,hk,hb,hs',_⟩ := named_contact B.triangle rfl
  have hc := J.fixed_tip_out h B hn X hs hst (by simp [hb] : c ∈ _) (by simp [hs'])
  have hkm : s(m, n) = s(u, y) ∨ s(m, n) = s(w, y) := hk ▸ B.side
  rw [Sym2.eq_iff,Sym2.eq_iff] at hkm
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  simp at hn
  rcases he.resolve_left hef with rfl|rfl
  · have ho : Apart s(u, x) s(v, w) := by
      intro z hz hz'
      rw [Sym2.mem_iff] at hz hz'
      grind only
    by_cases hm : m = u
    · refine .inr (.inl ⟨ho,?_⟩)
      rw [hs']
      intro z hz hz'
      rw [Sym2.mem_iff] at hz hz'
      grind only
    refine .inl ⟨ho,?_⟩
    rw [hb]
    intro z hz hz'
    rw [Sym2.mem_iff] at hz hz'
    grind only
  refine .inr (.inr ?_)
  rw [hb,hs']
  constructor <;> intro z hz hz' <;> rw [Sym2.mem_iff] at hz hz' <;> grind only

theorem SideBase.avoid_red (A : C.SideBase S f e a d r) (ha : Apart e t) : r ≠ t := by
  obtain ⟨z,hz,hz'⟩ := common_vertex_in_triangle A.triangle
    (by simp : e ∈ _) (by simp : r ∈ _)
  exact fun heq => ha z hz (heq ▸ hz')

theorem SideBase.avoid_base (A : C.SideBase S f e a d r) (ha : Apart e b) : a ≠ b := by
  obtain ⟨z,hz,hz'⟩ := common_vertex_in_triangle A.triangle
    (by simp : e ∈ _) (by simp : a ∈ _)
  exact fun heq => ha z hz (heq ▸ hz')

theorem RetainPattern.at_most_one (P : RetainPattern e t b s)
    (A : C.SideBase S f e a d r) (B : C.SideBase S f e a' d' r')
    (hna : ¬ Retained t b s a r) (hnb : ¬ Retained t b s a' r') : r = r' := by
  rcases P with ⟨ht,hb⟩|⟨ht,hs⟩|⟨hb,hs⟩
  · have h₁ : r = s := by_contra fun hne => hna ⟨A.avoid_red ht,hne,A.avoid_base hb⟩
    have h₂ : r' = s := by_contra fun hne => hnb ⟨B.avoid_red ht,hne,B.avoid_base hb⟩
    exact h₁.trans h₂.symm
  · have h₁ : a = b := by_contra fun hne => hna ⟨A.avoid_red ht,A.avoid_red hs,hne⟩
    have h₂ : a' = b := by_contra fun hne => hnb ⟨B.avoid_red ht,B.avoid_red hs,hne⟩
    subst a a'
    exact partner_of_same_red (show {e,r,b} ∈ triangles G by rw [pair_comm]; exact A.triangle)
      (show {e,r',b} ∈ triangles G by rw [pair_comm]; exact B.triangle)
  have h₁ : r = t := by_contra fun hne => hna ⟨hne,A.avoid_red hs,A.avoid_base hb⟩
  have h₂ : r' = t := by_contra fun hne => hnb ⟨hne,B.avoid_red hs,B.avoid_base hb⟩
  exact h₁.trans h₂.symm

theorem Three.keep_two {X : Type*} {P Q : X → Prop} (A : Three P)
    (h : ∀ k l, P k → P l → ¬ Q k → ¬ Q l → k = l) :
    Two (fun k => P k ∧ Q k) := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := A
  by_cases h₁ : Q a
  · by_cases h₂ : Q b
    · exact ⟨a,b,⟨ha,h₁⟩,⟨hb,h₂⟩,hab⟩
    exact ⟨a,c,⟨ha,h₁⟩,⟨hc,by_contra fun h₃ => hbc (h b c hb hc h₂ h₃)⟩,hac⟩
  exact ⟨b,c,⟨hb,by_contra fun h₂ => hab (h a b ha hb h₁ h₂)⟩,
    ⟨hc,by_contra fun h₃ => hac (h a c ha hc h₁ h₃)⟩,hbc⟩

include h hinj in
theorem RetainPattern.pair (P : RetainPattern e t b s) (he : e ∈ S) (hef : e ≠ f)
    (A : Three (C.BaseKey e)) :
    ∃ a d r a' d' r', C.SideBase S f e a d r ∧ C.SideBase S f e a' d' r' ∧
      Retained t b s a r ∧ Retained t b s a' r' ∧ Apart d d' ∧ r ≠ r' := by
  let Q := fun k => ∃ a d r, C.SideBase S f e a d r ∧ C.Tag r k ∧ Retained t b s a r
  have hh : Two (fun k => C.BaseKey e k ∧ Q k) := by
    apply A.keep_two
    rintro k l ⟨a,d,r,ha,hk,hr,ht⟩ ⟨a',d',r',ha',hl,hr',ht'⟩ hn hn'
    have H : C.SideBase S f e a d r := ⟨he,hef,ht,ha,hr⟩
    have H' : C.SideBase S f e a' d' r' := ⟨he,hef,ht',ha',hr'⟩
    have heq := P.at_most_one H H' (fun h => hn ⟨_,_,_,H,hk,h⟩)
      (fun h => hn' ⟨_,_,_,H',hl,h⟩)
    exact C.tag_unique h.feasible hk (heq.symm ▸ hl)
  obtain ⟨k,l,⟨_,a,d,r,H,hk,hA⟩,⟨_,a',d',r',H',hl,hB⟩,hne⟩ := hh
  exact ⟨_,_,_,_,_,_,H,H',hA,hB,C.same_edge_inputs_of_tags h hinj H.triangle H'.triangle
    rfl rfl H.call H'.call H.red H'.red hk hl hne,(C.tag_separation h.feasible hk hl hne).1⟩

end Tuza.ColorPlan
