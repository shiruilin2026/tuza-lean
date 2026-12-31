import Tuza.Direct22Plain

/-! ## §§16–17, 21. The same individual activation on each designated triangle -/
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
    {J : Type j} [Fintype J] {A : C.TicketSheet J} {D : A.Reserve}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


variable (gates : Head16 V) (debit : Edges V → ℚ) (I : Finset (Edges V))

def opening (I : Finset (Edges V)) (gates : Head16 V) : Omission V :=
  fun w s b T => b = true ∧ T ∈ I ∧ ¬ gates T w s

def price (T : Edges V) := debit T + 18 * chance16 (gates T)

theorem one (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (ht : T ∈ C.basicTriangles e) :
    Direct17.Bill C e (fun R w s => R = T ∧ gates R w s) (18 * chance16 (gates T)) := by
  obtain ⟨ht,f,hf,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  let Z w s c := gates {e,f,r} w s ∧ act e f c
  refine Direct17.controlled Z (fun w s => (act_local _ _).map (fun p => gates {e,f,r} w s ∧ p)
    |>.mono (by decide)) ?_ ?_
  · have hh (w s) : 72 * mass (Z w s) = 18 * bit (gates {e,f,r} w s) :=
      (triggered16 e (Z w s)).symm.trans
        (MultipleRow.buyOne16 e (Tuza.Requests.activation ht) (gates {e,f,r} w s))
    simp only [chance16,mul_expect,hh,le_refl]
  rintro w s K σ c _ ⟨rfl,hg⟩ hn
  exact ⟨by simp,hg,BlockKit.unpaid_act hn (C.single_edge_blue h.feasible hs he)
    (C.nonbase_blue hf)⟩

theorem many (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (hb : ∀ T ∈ I, ∃ e ∈ S, T ∈ C.basicTriangles e) :
    ∃ (W : JointDraw V → Coin V → C.MarkBuy) (z : JointDraw V → Coin V → C.MarkTally),
      (∀ w s, C.MarkBound (W w s) (z w s) 21 I.card) ∧
      (∀ w s σ c e, e ∈ W w s true σ c → fixed C S e) ∧
      (𝔼 w, 𝔼 s, C.tallyWeight (z w s)) + ((∑ T ∈ I, debit T : ℚ) : ℝ) ≤
        ((∑ T ∈ I, price gates debit T : ℚ) : ℝ) ∧
      ∀ w s (K : C.BlockKit) σ c T, T ∈ I → ¬K.secured true σ c T →
        Disjoint T (W w s true σ c) → ¬ gates T w s := by
  choose e he ht using fun i : I => hb i i.property
  choose Y hl hp hy hc using fun i : I => one gates h hs (he i) (ht i)
  refine ⟨fun w s => MarkBuy.pack fun i => Y i w s,
    fun w s b σ c => ∑ i, total16 C (Y i w s) b σ c,?_,?_,?_,?_⟩
  · intro w s
    simpa using (MarkBound.pack (Y := fun i => Y i w s)
      (u := fun i => total16 C (Y i w s)) (fun i => hl i w s)).relax
        (show 5 ≤ 21 by decide) le_rfl
  · intro w s σ c a ha
    obtain ⟨i,_,ha⟩ := mem_biUnion.mp ha
    exact .inl ((mem_singleton.mp (hy i w s σ c ha)).symm ▸ he i)
  · simp only [C.tally_sum,expect_sum_comm,price,sum_add_distrib,Rat.cast_add]
    rw [add_comm,←sum_attach I (fun T => 18 * chance16 (gates T)),Rat.cast_sum (s := I.attach)]
    exact add_le_add le_rfl (sum_le_sum fun i _ => hp i)
  intro w s K σ c T hm hn hd hg
  exact hc ⟨T,hm⟩ w s K σ c T ⟨rfl,hg⟩ hn (hd.mono_right
    (subset_biUnion_of_mem (fun i => Y i w s true σ c) (mem_univ (⟨T,hm⟩ : I))))

end
end Tuza.ColorPlan.RegularIndex.Direct22
