import Tuza.GuardAway

/-! # The transversal at the other single is impossible (Lemma 6.4) -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {R T : Finset (Sym2 V)} {I K : PageGroup (Sym2 V)}
  {u v x w y : V} {m k d e f r : Sym2 V}

theorem Branch.arm {i₀ i : T} {p : T → Finset (Sym2 V)} {κ a b c : T → Sym2 V}
    (B : C.Branch T i₀ p κ a b c) (hi : i ≠ i₀) :
    C.GuardArm T i₀.val (κ i₀) i.val (a i) (b i) (κ i) (c i) :=
  ⟨i.property,fun heq => hi (Subtype.ext heq),by rw [← B.eq]; exact (B.trans.2 i).1,
    B.calls i hi,B.tag i,B.trans.1.ne hi.symm⟩

/-- Convert an exposed base contact to the side representation for
the geometric cases, retaining the identity of the original source. -/
theorem Calls.at_side {Y : Finset (Sym2 V)}
    (A : C.Calls f d) (hsub : F \ C.B ⊆ H) (he : e ∈ T)
    (ht : Y ∈ triangles G) (heq : Y = {e,f,r}) (hr : r ∉ occupied H)
    (hd : d ∈ support K) :
    ∃ I ∈ books (F \ C.B), ∃ i j z, Side G H T I K i j z d ∧
      s(i,j) = e ∧ s(i,z) = f ∧ Y = tri i j z := by
  obtain ⟨i,j,z,hij,hiz,hjz,hY⟩ := named_contact ht heq
  obtain ⟨I,hI,hf,hd'⟩ := A
  have hio := C.ordinary hI
  have hiH : I ∈ books H := mem_filter.mpr ⟨hsub (mem_filter.mp hio).1,(mem_filter.mp hio).2⟩
  exact ⟨I,hio,i,j,z,⟨hY ▸ ht,hij ▸ he,hjz ▸ hr,hiH,hiz ▸ hf,hd',hd⟩,hij.symm,hiz.symm,hY⟩

theorem GuardAt.no_branch
    {i₀ : tri u w y} {p : tri u w y → Finset (Sym2 V)} {κ a b c : tri u w y → Sym2 V}
    (M : C.GuardAt (tri u v x) (tri u w y) m R s(u,v) s(u,w) s(v,w) (κ i₀))
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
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
  have ha' := B.arm hi
  have hb' := B.arm hj
  rw [hi₀] at ha' hb'
  exact (M.input_near h ha' hb' (B.trans.1.ne hij) hpair).elim h₁ h₂

end Tuza.ColorPlan
