import Tuza.ScarceReduction
import Tuza.DemandPayment
import Tuza.MultipleHits

/-! # Heads and tails tests indexed by exterior reds

An exterior class at a crossing demand activates exactly when its red
is noncrossing. The equivalent blue-edge test supplies a locality
witness and the probability bound for a finite family of classes.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Credits (bit halfPow)
open Tuza.Requests (act)
open Tickets (mass)
variable {c : V → Bool} {A B : Finset (Sym2 V)}

theorem act_iff_red (ht : {e,a,r} ∈ triangles G) :
    act e a c ↔ Cut.same c e = false ∧ Cut.same c r = true := by
  obtain ⟨x,y,z,rfl,rfl,rfl,_⟩ := named_contact ht rfl
  simp only [act,Simultaneous,Cut.same_mk]
  cases c x <;> cases c y <;> cases c z <;> decide

def OuterList (C : ColorPlan G F) (e : Sym2 V) (A : Finset (Sym2 V)) : Prop :=
  ∀ r ∈ A, C.BasicKey e r ∨ C.ExteriorOption e r

def redActive (e : Sym2 V) (A : Finset (Sym2 V)) (c : V → Bool) :=
  Cut.same c e = false ∧ ∃ r ∈ A, Cut.same c r = true

theorem basic_outer (C : ColorPlan G F) (e : Sym2 V) : C.OuterList e (C.basicKeys e) :=
  fun _ h => .inl (C.mem_basicKeys.mp h)

theorem options_outer (C : ColorPlan G F) (e : Sym2 V) : C.OuterList e (C.exteriorOptions e) :=
  fun _ h => .inr (mem_exteriorOptions.mp h)

theorem shared_outer (C : ColorPlan G F) (e k l : Sym2 V) :
    C.OuterList e (C.sharedKeys e k l) := fun _ h => C.basic_outer e _ (mem_inter.mp h).1

theorem OuterList.union (H : C.OuterList e A) (J : C.OuterList e B) : C.OuterList e (A ∪ B) :=
  fun r hr => (mem_union.mp hr).elim (H r) (J r)

theorem OuterList.mono (H : C.OuterList e A) (hx : B ⊆ A) : C.OuterList e B :=
  fun r hr => H r (hx hr)

theorem OuterList.choose (H : C.OuterList e A) (hf : IsFeasible (triangles G) F) :
    ∃ b : Sym2 V → Sym2 V, C.Tests e (A.image b) ∧
      (∀ r ∈ A, {e,b r,r} ∈ triangles G ∧ r ∉ extended G F) ∧
      ∀ c, redActive e A c ↔ Cut.same c e = false ∧ ¬ Pass e (A.image b) c := by
  have hu (r) (hr : r ∈ A) : ∃ a, a ∈ C.blue ∧ {e,a,r} ∈ triangles G ∧ r ∉ extended G F := by
    rcases H r hr with ⟨ho,a,ha,ht⟩|L
    · exact ⟨a,C.nonbase_blue ha,ht,ho⟩
    obtain ⟨a,_,ha,ht⟩ := L.triangle
    exact ⟨a,ha.blue hf,ht,L.1⟩
  let : Nonempty (Sym2 V) := ⟨e⟩
  choose! b hb ht ho using hu
  refine ⟨b,?_,fun r hr => ⟨ht r hr,ho r hr⟩,?_⟩
  · intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    exact ⟨hb _ hr,r,.inl (ho _ hr),ht _ hr⟩
  intro c
  refine and_congr_right fun he => ⟨?_,?_⟩
  · rintro ⟨r,hr,hs⟩ hp
    have hm := hp.2 _ (mem_image_of_mem b hr)
    rw [((act_iff_red (ht _ hr)).mpr ⟨he,hs⟩).2] at hm
    contradiction
  intro hh
  by_contra! hn
  apply hh
  refine ⟨he,fun a ha => ?_⟩
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  by_contra hx
  exact hn r hr (Trial.red_same (ht _ hr) he (Bool.eq_false_iff.mpr hx))

theorem OuterList.chance (H : C.OuterList e A) (hf : IsFeasible (triangles G) F)
    (he : e ∈ G.edgeSet) :
    mass (redActive e A) ≤ (1 - halfPow A.card) / 2 := by
  obtain ⟨b,D,_,hh⟩ := H.choose hf
  have hm : mass (redActive e A) + (𝔼 c, bit (Pass e (A.image b) c)) = 1/2 := by
    rw [mass,← expect_add_distrib,← Cut.edge_half he false]
    refine expect_congr rfl fun c _ => ?_
    by_cases hs : Pass e (A.image b) c
    · simp [hh,hs,hs.1]
    by_cases hx : Cut.same c e = false <;> simp [hh,hs,hx,bit]
  have hd := D.chance hf he
  rw [Credits.halfPow_succ] at hd
  linarith only [hm,hd,Credits.halfPow_anti (card_image_le (s := A) (f := b))]

theorem OuterList.local_bits (H : C.OuterList e A) (hf : IsFeasible (triangles G) F) :
    ∃ W : Finset V, W.card ≤ A.card + 2 ∧ ∀ c d : V → Bool, (∀ v ∈ W, c v = d v) →
       Cut.same c e = Cut.same d e ∧ (redActive e A c ↔ redActive e A d) := by
  obtain ⟨b,D,_,hh⟩ := H.choose hf
  obtain ⟨W,hw,hg⟩ := tests_local_bits D
  refine ⟨W,hw.trans (Nat.add_le_add_right card_image_le _),fun c d he => ?_⟩
  obtain ⟨ha,hb⟩ := hg c d he
  rw [hh,hh,ha,hb]
  simp

theorem Incidence.at_outer {K : C.BlockKit} {σ : C.B → Fin 3}
    (I : C.Incidence S T e k) (hf : IsFeasible (triangles G) F)
    (hn : ¬ K.secured true σ c T) :
    (C.BasicKey e k ∨ C.ExteriorOption e k) ∧ Cut.same c e = false ∧ Cut.same c k = true := by
  obtain ⟨he,r,hr,hred,hc⟩ := I.unpaid hn
  have hext : r ∉ extended G F := hred.resolve_right fun hm =>
    hn ⟨_,hr,.inr (K.paid_head hf σ hm hc)⟩
  have heq := C.tag_exterior hext (I.key_of_red hf hr hred)
  subst k
  obtain ⟨ht,_,_,he',a,ha,t,hred',htag,rfl⟩ := I
  obtain rfl := C.exterior_tag htag hext
  exact ⟨blue_contact_outer ha hext ht,he,hc⟩

theorem Incidence.full (I : C.Incidence S T e k) : T ∈ C.fullTriangles e := by
  obtain ⟨ht,_,_,_,a,ha,r,hr,_,rfl⟩ := I
  exact C.mem_fullTriangles.mpr ⟨ht,_,ha,r,hr,rfl⟩


end
end Tuza.ColorPlan

