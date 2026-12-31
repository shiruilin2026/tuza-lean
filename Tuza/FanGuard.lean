import Tuza.FanGuardAway
import Tuza.FanGateTrade

/-! # A dispensable incidence at a single partner forbids a choice (§10.2) -/

namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {u v x w y a b : V}

theorem FanGate.no_branch
    {i₀ : tri u w y} {p : tri u w y → Finset (Sym2 V)} {κ a b c : tri u w y → Sym2 V}
    (M : C.FanGate u v x w y)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    {l : V} {I₀ J₀ : PageGroup (Sym2 V)} (R : C.OrdinaryChoice v x l I₀ J₀)
    (B : C.Branch (tri u w y) i₀ p κ a b c)
    (hi₀ : i₀.val = s(u,w)) (hp₀ : p i₀ = tri u v w) (hb₀ : b i₀ = s(v,w)) : False := by
  let i : tri u w y := ⟨s(u,y),tip_edge _ _ _⟩
  let j : tri u w y := ⟨s(w,y),by simp [tri]⟩
  have ht := tri_distinct ((h.feasible.valid _ M.other).subset (mem_singleton_self _))
  have hi : i ≠ i₀ := by
    intro heq
    have hh := (congrArg Subtype.val heq).trans hi₀
    change s(u,y) = s(u,w) at hh
    rw [Sym2.eq_iff] at hh
    grind only
  have hj : j ≠ i₀ := by
    intro heq
    have hh := (congrArg Subtype.val heq).trans hi₀
    change s(w,y) = s(u,w) at hh
    rw [Sym2.eq_iff] at hh
    grind only
  have hij : i ≠ j := by
    intro heq
    have hh : s(u,y) = s(w,y) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hh
    grind only
  obtain ⟨H,ho,hsub,hout,hcore,_⟩ := C.expose_tracked h M.other B.trans B.red B.eq
  have ha := B.calls i hi
  have hb := B.calls j hj
  have hd := hcore i _ ha
  have he := hcore j _ hb
  have hn := C.nonavoidable_pair h M.other B.trans B.blue B.red B.eq ho hsub hout hinj hij ha hb
  obtain ⟨K,hK,hdK,heK,hall,_⟩ := ho.feasible.blocked_at hd he hn
  obtain ⟨I,_,i₁,i₂,z,A,hA,hA',hp⟩ := ha.at_side hsub i.property
    (B.trans.2 i).1 (B.eq i) (hout i) hdK
  obtain ⟨J,hJ,j₁,j₂,z',A',hB,hB',hp'⟩ := hb.at_side hsub j.property
    (B.trans.2 j).1 (B.eq j) (hout j) heK
  obtain ⟨hpair,hbases⟩ := B.paired i hi j hj hij
  have hdis := B.trans.separated h M.other hij
  have hY := B.trans.separated h M.other hi.symm
  have hZ := B.trans.separated h M.other hj.symm
  rw [hp,hp'] at hdis
  rw [hp₀,hp] at hY
  rw [hp₀,hp'] at hZ
  rw [← hA',← hB'] at hbases
  obtain ⟨h₁,h₂⟩ := M.inputs_away h ho hsub (hb₀ ▸ hout i₀) hK A A' hJ hA hB
    hd he hall hpair.ends hbases hdis hY hZ
  have hκ : κ i₀ = s(v,w) := (C.tag_exterior M.outer (q := κ i₀) (hb₀ ▸ B.tag i₀)).symm
  have ha' := B.arm hi
  have hb' := B.arm hj
  rw [hi₀,hκ] at ha' hb'
  have hy' := B.trans.separated h M.other hi.symm
  have hz' := B.trans.separated h M.other hj.symm
  rw [hp₀,B.eq i,book_sides] at hy'
  rw [hp₀,B.eq j,book_sides] at hz'
  exact (M.input_near h R ha' hb' hy' hz' (B.trans.1.ne hij) hpair).elim h₁ h₂

theorem FanGate.no_choice (M : C.FanGate u v x w y)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hd : C.Dispensable (tri u w y) (tri u v w))
    {l : V} {I J : PageGroup (Sym2 V)} (R : C.OrdinaryChoice v x l I J) : False := by
  obtain ⟨hpartner,p,κ,hp,i₀,hp₀⟩ := hd
  obtain ⟨a,b,c,B⟩ := C.branch_at h M.other hp hinj i₀ (by rwa [hp₀])
  have hi : i₀.val ∈ tri u v w := by rw [← hp₀,B.eq]; simp
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hi
  have hu : s(u,v) ∈ tri u v x := by simp [tri]
  have hn : i₀.val ≠ s(u,v) := fun he =>
    disjoint_right.mp (M.sep h.feasible) i₀.property (he.symm ▸ hu)
  have hn' : i₀.val ≠ s(v,w) := fun he => C.tag_out h.feasible M.tag
    (IsFeasible.single_sub (C.single_ordinary M.other) (he ▸ i₀.property))
  have hi₀ := (hi.resolve_left hn).resolve_right hn'
  have hb : b i₀ ∈ tri u v w := by rw [← hp₀,B.eq]; simp
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hb
  have hout := C.red_out h.feasible (B.red i₀)
  have h₁ := IsFeasible.single_sub (C.single_ordinary M.single) hu
  have h₂ := IsFeasible.single_sub (C.single_ordinary M.other) (by simp [tri] : s(u,w) ∈ _)
  have hb₀ := (hb.resolve_left (ne_of_mem_of_not_mem h₁ hout).symm).resolve_left
    (ne_of_mem_of_not_mem h₂ hout).symm
  exact M.no_branch h hinj R B hi₀ hp₀ hb₀

/-- Lemma 10.2, with the two single partners of the fan specified explicitly. -/
theorem fan_guard (C : ColorPlan G F) (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hs : {tri a x y} ∈ F) (A : C.FanLengths a x y u) (ht : {tri x u b} ∈ F)
    (hmate : ∃ Q : Finset (Sym2 V), {Q} ∈ F ∧ s(y,u) ∈ Q)
    (hd : C.Dispensable (tri x u b) (tri a x u)) {p : V} {i j : PageGroup (Sym2 V)} :
    ¬ C.OrdinaryChoice a y p i j := by
  have hs' : {tri x a y} ∈ F := by rw [tri_swap]; exact hs
  rw [tri_swap a] at hd
  have hx := (A.first_tip u).mpr rfl
  have hy := (A.second_tip u).mpr rfl
  have hout := (C.fan_basic_keys h hs hx hy).1.1
  obtain ⟨_,hw⟩ := hx
  have htw : tri x a u ∈ triangles G := by rw [tri_swap]; exact hw.1
  have hne : tri x a y ≠ tri x u b := by
    intro heq
    have ha := (tri_distinct htw).2.1
    have hue : s(x,u) ∈ tri x a y := by rw [heq]; simp [tri]
    have hS := (h.feasible.valid _ hs').subset (mem_singleton_self _)
    have hau := triangle_ends hS (show s(x,a) ∈ _ by simp [tri]) hue (by simp) (by simp) ha
    exact hout (mem_union_left _ (IsFeasible.single_sub hs' hau))
  obtain ⟨Q,hQ,hyu⟩ := hmate
  have M : C.FanGate x a y u b := ⟨hs',ht,hne,A,hout,by rwa [← book_sides],
    mem_biUnion.mpr ⟨_,C.single_ordinary hQ,by simpa using hyu⟩⟩
  exact fun R => M.no_choice h hinj hd R

end Tuza.ColorPlan
