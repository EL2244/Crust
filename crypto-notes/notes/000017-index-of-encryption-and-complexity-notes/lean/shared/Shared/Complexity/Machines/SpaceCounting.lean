import Shared.Complexity.Definitions.Promise
import Shared.Complexity.Machines.PSPACE
import Shared.Complexity.PolyTime.Binary.Nat

/-! Counting exactly in polynomial space. So the randomized classes lie in PSPACE. -/

noncomputable section

namespace Complexity

variable {α : Type} {e : α → Tree} {r : α → List Bool → Prop} {m : α → ℕ}

/-- **The number of strings** of a given length that have a property, in binary. -/
theorem SpaceDec.count (hr : SpaceDec (ext e fun _ => List Bool) fun x => r x.1 x.2) (hm : PTime e m) :
    SpaceFun e fun a => Binary.mk (Nat.card {x : Fin (m a) → Bool // r a (List.ofFn x)}) := by
  classical
  let good (a : α) (w : List Bool) := w.length = m a ∧ r a w
  let σ (a : α) (i : ℕ) := ((Finset.range i).filter fun j => good a (stringAt j)).card
  have test : SpaceDec (ext e fun _ => List Bool × Binary ℕ) fun x => good x.1 x.2.1 :=
    (PDec.eq PTime.var.fst.length hm.weaken).space.and
      (hr.pull (fun x : Σ _ : α, List Bool × Binary ℕ => ⟨x.1, x.2.1⟩) (ptree_ext.node PTime.var.fst))
  have more : PTime (ext e fun _ => List Bool × Binary ℕ) fun x => Binary.mk (x.2.2.val + 1) :=
    BTime.addNat (m := fun x : Σ _ : α, List Bool × Binary ℕ => x.2.2.val) (PTime.var (ι := fun _ => List Bool × Binary ℕ)).snd
      (PTime.const 1).btime
  have same : PTime (ext e fun _ => List Bool × Binary ℕ) fun x => x.2.2 := PTime.var.snd
  refine (SpaceFun.recurrence (σ := fun a i => Binary.mk (σ a i))
    (next := fun a x => bif decide (good a x.1) then ⟨x.2.val + 1⟩ else x.2) (fun a i _ => ?_) (hm.succ.replicate (.const false))
    (PTime.const (Binary.mk 0)).space
    (test.decide.map (fun x b => bif b then Binary.mk (x.2.2.val + 1) else x.2.2) (.cond .var more.weaken same.weaken))
    (((PBound.const 4).mul hm.pbound).add (.const 5)) fun a i hi => ?_).congr fun a => congrArg Binary.mk ?_
  · by_cases h : good a (stringAt i) <;> simp [σ, Finset.range_add_one, Finset.filter_insert, h]
  · have le : σ a i ≤ i := (Finset.card_filter_le ..).trans_eq (Finset.card_range i)
    have rank : stringRank (List.replicate (m a).succ false) + 1 = 2 ^ (m a + 1) := stringRank_replicate _
    have log : (σ a i).log2 < m a + 1 := by
      by_cases zero : σ a i = 0
      · simp [zero]
      · exact (Nat.log2_lt zero).2 (by omega)
    refine (Tree.size_ofBits_le ((List.range ((σ a i).log2 + 1)).map (σ a i).testBit)).trans ?_
    rw [List.length_map, List.length_range]
    omega
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun x _ => stringRank (List.ofFn x)) (fun x hx => ?_)
      (fun _ _ _ _ h => List.ofFn_injective (stringRank_injective h)) fun j hj => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (stringRank_lt_iff.2 (by simp)), by simpa [good] using hx⟩
    · obtain ⟨length, yes⟩ := (Finset.mem_filter.1 hj).2
      have tuple (l : List Bool) (n) (hn : l.length = n) : ∃ y : Fin n → Bool, List.ofFn y = l := hn ▸ ⟨l.get, List.ofFn_get l⟩
      obtain ⟨x, hx⟩ := tuple _ _ length
      exact ⟨x, by simpa [hx] using yes, by simp [hx]⟩

/-- Comparing a probability with a fraction. -/
theorem SpaceDec.le_coinProb (hr : SpaceDec (ext e fun _ => List Bool) fun x => r x.1 x.2) (hm : PTime e m) {p q : α → ℕ}
    (hp : BTime e p) (hq : BTime e q) (pos : ∀ a, 0 < q a) : SpaceDec e fun a => (p a : ℝ) / q a ≤ coinProb (m a) (r a) := by
  have two : BTime e fun a => p a * 2 ^ m a := hp.mulNat ((PTime.const 2).btime.powNat hm)
  have var : BTime (ext e fun _ => Binary ℕ) fun x => x.2.val := PTime.var (ι := fun _ => Binary ℕ)
  refine ((hr.count hm).test (fun a n => p a * 2 ^ m a ≤ n.val * q a)
    (.leBinary (PTime.weaken two) (var.mulNat (PTime.weaken hq)))).congr fun a => ?_
  rw [coinProb, div_le_div_iff₀ (Nat.cast_pos.2 (pos a)) (by positivity)]
  norm_cast

theorem SpaceDec.likely (hr : SpaceDec (ext e fun _ => List Bool) fun x => r x.1 x.2) (hm : PTime e m) :
    SpaceDec e fun a => 2 / 3 ≤ coinProb (m a) (r a) := by
  simpa using hr.le_coinProb hm (PTime.const 2).btime (PTime.const 3).btime fun _ => Nat.succ_pos 2

theorem BPP_subset_PSPACE : BPP ⊆ PSPACE := fun _ ⟨V, c, hV, yes, no⟩ =>
  mem_PSPACE_iff.2 <| (SpaceDec.likely (r := fun x w => (x, w) ∈ V)
    (hV.pdec.pull (fun x : Σ _ : List Bool, List Bool => (x.1, x.2)) .self).space (PTime.self.codeLength.poly c)).congr fun x =>
      ⟨yes x, fun h => by_contra fun out => absurd (h.trans (no x out)) (by norm_num)⟩

private theorem spaceDec_triple {V : Set (List Bool × List Bool × List Bool)} (hV : PolyDecidable V) :
    SpaceDec (ext (ext enc fun _ : List Bool => List Bool) fun _ => List Bool) fun x => (x.1.1, x.1.2, x.2) ∈ V :=
  (hV.pdec.pull _ (PTime.self.weaken.weaken.pair (PTime.var.weaken.pair .var))).space

theorem MA_subset_PSPACE : MA ⊆ PSPACE := fun _ ⟨V, c, hV, yes, no⟩ =>
  have m := (PTime.self (α := List Bool)).codeLength.poly c
  mem_PSPACE_iff.2 <| (SpaceDec.ex (r := fun x w => 2 / 3 ≤ coinProb (poly c (codeLength x)) fun r => (x, w, r) ∈ V)
    (SpaceDec.likely (r := fun (x : Σ _ : List Bool, List Bool) r => (x.1, x.2, r) ∈ V) (spaceDec_triple hV) m.weaken) m).congr fun x =>
      ⟨yes x, fun ⟨w, _, h⟩ => by_contra fun out => absurd (h.trans (no x out w)) (by norm_num)⟩

theorem AM_subset_PSPACE : AM ⊆ PSPACE := by
  rintro L ⟨V, c, hV, yes, no⟩
  have m : PTime enc fun x : List Bool => poly c (codeLength x) := PTime.self.codeLength.poly c
  have reply := SpaceDec.ex (r := fun (x : Σ _ : List Bool, List Bool) w => (x.1, x.2, w) ∈ V) (spaceDec_triple hV) m.weaken
  have likely := SpaceDec.likely
    (r := fun (x r : List Bool) => ∃ w : List Bool, w.length ≤ poly c (codeLength x) ∧ (x, r, w) ∈ V) reply m
  dsimp only at yes no
  refine mem_PSPACE_iff.2 (likely.congr fun x => ⟨fun h => ?_, fun h => by_contra fun out => ?_⟩)
  · exact yes x h
  · exact absurd (le_trans h (no x out)) (by norm_num)

end Complexity
