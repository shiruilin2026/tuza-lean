import Tuza.GuardSelect

/-! # Compatible ordinary choices exclude a shared contact (Lemma 6.2) -/
namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R U W : Finset (Sym2 V)} {m n a b r k e f g p s l t q : Sym2 V}

theorem LooseWitness.after_choices (B : C.LooseWitness e g s l)
    (h : IsFeasible (triangles G) F) (ho : IsFeasible (triangles G) H)
    (hsub : F \ C.B ⊆ H) (ha : IsFeasible (triangles G) A)
    (hb : bases A ⊆ bases H) (hos : occupied A ⊆ insert r (occupied H))
    (htag : C.Tag r k) (hkl : k ≠ l) (hs : s ∉ occupied H) (he : e ∉ occupied A) :
    Disjoint ({e,g,s} : Finset _) (occupied A) ∨ HasPartner A {e,g,s} := by
  have hsn : s ∉ occupied A := fun hm => hs ((mem_insert.mp (hos hm)).resolve_left
    (C.tag_separation h B.tag htag hkl.symm).1)
  refine ha.free_or_partner ?_ (C.retain_nonbase ho hsub hb B.partner)
  intro u hu huo
  simp only [mem_insert,mem_singleton] at hu
  grind only

namespace GuardPair
variable (J : C.GuardPair S T m n R U a b r k) (h : IsOptimal (triangles G) F)
include J h

/-- The two partner edges are different, and no partner can use the
opposite demand since that would give a second common witness. -/
theorem selected_disjoint (he : e ∈ S) (hf : f ∈ T)
    (A : C.LooseWitness e g s l) (B : C.LooseWitness f p t q)
    (hkl : k ≠ l) (hkq : k ≠ q) (hlq : l ≠ q) (hgp : g ≠ p) :
    Disjoint ({e,g,s} : Finset _) {f,p,t} := by
  have hgt : g ∉ T := fun hg => hkl (J.common_class h he hg A.tag A.triangle)
  have hps : p ∉ S := fun hp => hkq (J.flip.common_class h hf hp B.tag B.triangle)
  have hef : e ≠ f := fun heq => disjoint_left.mp (J.separate h.feasible) he (heq.symm ▸ hf)
  have hst := (C.tag_separation h.feasible A.tag B.tag hlq).1
  have hso := C.tag_out h.feasible A.tag
  have hto := C.tag_out h.feasible B.tag
  have heo := IsFeasible.single_sub (C.single_ordinary J.left.single) he
  have hfo := IsFeasible.single_sub (C.single_ordinary J.right.single) hf
  have hgo := (mem_sdiff.mp A.partner).1
  have hpo := (mem_sdiff.mp B.partner).1
  refine disjoint_left.mpr fun x hx hy => ?_
  simp only [mem_insert,mem_singleton] at hx hy
  grind only

/-- The partner gain of the two disjoint witnesses exceeds the loss
of the intermediate family, including when partners are repeated. -/
theorem impossible : False := by
  obtain ⟨e,he,hea,hem⟩ := J.other h.feasible
  obtain ⟨f,hf,hfb,hfn⟩ := J.flip.other h.feasible
  obtain ⟨l,hl,hlk⟩ := (J.left.lists e he hem).avoid k
  obtain ⟨g,s,B⟩ := hl.witness
  obtain ⟨p,t,q,B',hkq,hlq,hgp⟩ := J.select_second h he hf B hlk.symm hfb hfn
  have hdis := J.selected_disjoint h he hf B B' hlk.symm hkq hlq hgp
  obtain ⟨H,ho,hsub,hrH,hsH,htH⟩ := C.expose_three_tags h J.tag B.tag B'.tag hlk.symm hkq hlq
  obtain ⟨A,ha,hcost,hb,hos,hleft,hright⟩ := J.stage h.feasible ho.feasible hsub hrH
  have h₁ := B.after_choices h.feasible ho.feasible hsub ha hb hos J.tag hlk.symm hsH
    (hleft _ he hea hem)
  have h₂ := B'.after_choices h.feasible ho.feasible hsub ha hb hos J.tag hkq htH
    (hright _ hf hfb hfn)
  have hp : IsPacking (triangles G) {{e,g,s},{f,p,t}} :=
    ((empty_packing _).insert B'.triangle (by simp)).insert B.triangle (by intro u hu; obtain rfl := mem_singleton.mp hu; exact hdis)
  have hne : ({e,g,s} : Finset _) ≠ {f,p,t} := by
    intro heq
    exact disjoint_left.mp hdis (by simp : e ∈ _) (by rw [← heq]; simp)
  have hmax := ho.free_gain (triangles_triple G) ha hp (by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact h₁
    · exact h₂)
  rw [card_pair hne] at hmax
  omega

end GuardPair

/-- Lemma 6.2. A full contact cannot meet both regular singles when
their respective choices are compatible. -/
theorem independent (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (L : C.Regular S m R) (M : C.Regular T n U) (hne : S ≠ T)
    (hc : C.Compatible m n R U) (hw : W ∈ triangles G) (hcontact : C.Contact W) :
    Disjoint W S ∨ Disjoint W T := by
  by_contra! hn
  obtain ⟨a,ha,has⟩ := not_disjoint_iff.mp hn.1
  obtain ⟨b,hb,hbt⟩ := not_disjoint_iff.mp hn.2
  obtain ⟨r,hr,hred,_⟩ := hcontact
  obtain ⟨k,htag⟩ := C.tag_of_red hred
  have hsep : Disjoint S T := by
    simpa using (show Disjoint (support {S}) (support {T}) from
      h.feasible.disjoint L.single M.single (by simpa using hne))
  have hab : a ≠ b := fun heq => disjoint_left.mp hsep has (heq.symm ▸ hbt)
  have hro := C.tag_out h.feasible htag
  have har : a ≠ r := fun heq => hro (heq ▸ IsFeasible.single_sub (C.single_ordinary L.single) has)
  have hbr : b ≠ r := fun heq => hro (heq ▸ IsFeasible.single_sub (C.single_ordinary M.single) hbt)
  have heq : ({a,b,r} : Finset _) = W :=
    eq_of_subset_of_card_le (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hr)))
      (by rw [triangles_triple _ _ hw]; simp [hab,har,hbr])
  exact (show C.GuardPair S T m n R U a b r k from
    ⟨L,M,hne,hc,has,hbt,heq.symm ▸ hw,htag⟩).impossible h

variable {x y z d : V} {i j : PageGroup (Sym2 V)}

/-- The list conditions from §4 imply regularity as soon as the unused
edge has an ordinary choice. The medium case is excluded by rigidity. -/
theorem regular_of_lists (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (hs : {tri x y z} ∈ F)
    (hc : C.OrdinaryChoice x y d i j) (hl : C.UnusedLists s(x,z) s(y,z) s(x,y)) :
    C.Regular (tri x y z) s(x,y) (tri x y d) := by
  have hx : s(x,z) ∈ tri x y z := tip_edge _ _ _
  have hy : s(y,z) ∈ tri x y z := by simp [tri]
  have hxy : s(x,y) ∈ tri x y z := by simp [tri]
  have ht := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have hne : s(x,z) ≠ s(y,z) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  have hne' : s(x,z) ≠ s(x,y) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  have hne'' : s(y,z) ≠ s(x,y) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  have hclear := C.unused h hinj hs hx hy hxy hne hne' hne'' hl
  refine ⟨hs,hxy,fun l hw => hclear ⟨l,.inl hw⟩,?_,x,y,d,i,j,rfl,rfl,hc⟩
  have htwo : Two (C.BasicKey s(x,z)) ∧ Two (C.PlainKey s(y,z)) := by
    rcases hl with h₁|⟨⟨a,b,ha,hb,hab⟩,_,⟨k,l,hk,hl,hkl⟩,_⟩|⟨⟨a,b,_,ha,hb,_,hab,_⟩,hy⟩
    · exact h₁
    · exact False.elim (C.medium_nonregular h (show {tri y x z} ∈ F by rwa [tri_swap])
        hc.swap ha hb hk hl hab hkl)
    · exact ⟨⟨a,b,ha,hb,hab⟩,hy⟩
  intro e he hn
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  rcases he.resolve_left hn with rfl|rfl
  · obtain ⟨a,b,ha,hb,hab⟩ := htwo.1
    exact ⟨a,b,ha.loose,hb.loose,hab⟩
  · obtain ⟨a,b,ha,hb,hab⟩ := htwo.2
    exact ⟨a,b,ha.loose,hb.loose,hab⟩

/-- A direct bridge from the cardinality bounds on actual witness lists. -/
theorem regular_of_strong (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (hs : {tri x y z} ∈ F)
    (hc : C.OrdinaryChoice x y d i j) (hl : C.StrongBounds s(x,z) s(y,z) s(x,y)) :
    C.Regular (tri x y z) s(x,y) (tri x y d) :=
  C.regular_of_lists h hinj hs hc (C.strong_lists h hs (tip_edge _ _ _) (by simp [tri]) hl)

end Tuza.ColorPlan
