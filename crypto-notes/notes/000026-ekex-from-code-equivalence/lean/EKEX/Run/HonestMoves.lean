import EKEX.Run.PlanCircuits

/-! # The honest moves have small circuits

A syndrome is itself a member of its coset, so a party can use it in place of the opening that it does not know. -/

noncomputable section
namespace EKEX
open Complexity Matrix Run Schedule
set_option synthInstance.maxSize 4000

namespace Run
variable {p : ℕ} [Modulus p] {I J : Type} [Coordinates I] [Coordinates J] {B : Commitment p I}

theorem commit_syndrome (h : echelon B.code *ᵥ B.syndrome = B.syndrome) : commit B.code B.syndrome = B := Commitment.ext rfl h

theorem map_malformed (h : ¬echelon B.code *ᵥ B.syndrome = B.syndrome) (f : (I → ZMod p) → J → ZMod p) : B.map f = .ofCoset ∅ :=
  congrArg Commitment.ofCoset (Set.eq_empty_of_forall_notMem fun _ ⟨z, e, _⟩ => h (by
    rw [← show echelon B.code *ᵥ z = B.syndrome from congrArg Commitment.syndrome e]; simp))

theorem delete_eq (t : J → ZMod p) (B : Commitment p (J ⊕ I)) : B.delete t =
    let z := solution (of fun i j => echelon B.code i (.inr j)) (B.syndrome - echelon B.code *ᵥ Sum.elim t 0)
    if echelon B.code *ᵥ Sum.elim t z = B.syndrome then commit (B.code.restrict Sum.inr) z else .ofCoset ∅ := by
  have system (z) : (of fun i j => echelon B.code i (.inr j)) *ᵥ z = B.syndrome - echelon B.code *ᵥ Sum.elim t 0 ↔
      echelon B.code *ᵥ Sum.elim t z = B.syndrome := by
    rw [eq_sub_iff_add_eq']
    exact Eq.congr_left (by ext; simp [mulVec, dotProduct, Fintype.sum_sum_type])
  dsimp only
  split_ifs with h
  · exact (congrArg (Commitment.delete t) (Commitment.ext (x := commit B.code _) (y := B) rfl h).symm).trans (delete_commit _ t)
  · exact congrArg Commitment.ofCoset (Set.eq_empty_of_forall_notMem fun z e =>
      h ((system _).1 (mulVec_solution ⟨z, (system z).2 (congrArg Commitment.syndrome e)⟩)))

end Run

namespace Schedule
variable {S : Schedule} {r V : ℕ} {p : ℕ} [Modulus p] (valid : S.Valid)
include valid

theorem Valid.samples_reply (lt : r < S.last) : Samples (fun x : (Matrix _ _ (ZMod p) × (Fin S.marked → ZMod p)) × Commitment p (S.Coord r) =>
    S.reply r ⟨fun _ => x.1.1, fun _ => x.1.2⟩ x.2) (22 * 2 ^ 64) := by
  obtain ⟨_, _, _, _⟩ := (valid.2.1 r lt.le).bounds
  obtain ⟨_, _, _, _⟩ := (valid.2.1 (r + 1) lt).bounds
  obtain ⟨_, _, _, _⟩ := (valid.2.2 r lt).bounds
  have form (bob : BobScript p S.marked) (B) : S.reply r bob B = (S.answer r (bob.turn r) (bob.shift r) (B.code, B.syndrome)).map fun a =>
      if echelon B.code *ᵥ B.syndrome = B.syndrome then a.1 else ⟨a.1.joined, a.1.deleted, .ofCoset ∅⟩ := by
    split_ifs with h
    · exact (congrArg _ (commit_syndrome h).symm).trans (S.reply_commit r bob (B.code, B.syndrome))
    · simp only [reply, map_malformed h, answer, Law.bind_map, Law.map_map, replyOf, Law.map_const]
  circuit [form]

theorem Valid.samples_relay (lt : r < S.last) :
    Samples (fun x : (Fin S.marked → ZMod p) × (S.Coord r → ZMod p) × S.Reply r p => S.relay r x.1 x.2.1 x.2.2) (2 ^ 66) := by
  obtain ⟨_, _, _, _⟩ := (valid.2.1 r lt.le).bounds
  obtain ⟨_, _, _, _⟩ := (valid.2.1 (r + 1) lt).bounds
  obtain ⟨_, _, _, _⟩ := (valid.2.2 r lt).bounds
  have : HasCirc (fun x : _ × Commitment p (S.Deleted r ⊕ S.Coord (r + 1)) => x.2.delete x.1) (2 ^ 62) := by circuit [delete_eq]
  have form (g : Mask (S.n (r + 1))) (c) (B : Commitment p (S.Coord (r + 1))) : (B.map fun y => g.apply (y + c)) =
      if echelon B.code *ᵥ B.syndrome = B.syndrome then commit (push (signed (after _ g)) B.code) (g.apply (B.syndrome + c)) else .ofCoset ∅ := by
    split_ifs with h
    · exact (congrArg _ (commit_syndrome h).symm).trans (map_commit _ fun x => by simp only [mask_eq, map_add, zero_add])
    · exact map_malformed h _
  circuit [relay, form]

theorem Valid.samples_send (le : r ≤ S.last) (few : V ≤ 400) (D : ℕ) :
    Samples (fun x : (Fin V → Bool × (Fin S.marked → ZMod p)) × (Fin V → S.Past p r × Option (S.Offer r p)) =>
      (S.send r D (fun i => ⟨fun _ => (x.1 i).1, fun _ => (x.1 i).2⟩) x.2).map fun s i => ((s i).offer, (s i).planted)) (2 ^ 76) := by
  have sized := valid.2.1 r le
  obtain ⟨_, _, _, long⟩ := sized.bounds
  obtain ⟨_, _, _⟩ := sized.chart_bounds
  have := samples_interpolate (p := p) (D := D) few long
  have form (alice : Fin V → AliceScript p S.marked) (before) : ((S.send r D alice before).map fun s i => ((s i).offer, (s i).planted)) =
      (interpolate D fun i => (before i).2.map Prod.fst).bind fun body => Law.pi fun i =>
        (before i).2.elim ((S.fresh r (alice i) (before i).1 (body i)).map fun s => (s.offer, s.planted)) fun offer => .pure (offer, 0) := by
    rw [send, Law.bind_map]
    refine Law.bind_congr _ fun body => (Law.pi_map _ fun _ (s : S.State r p) => (s.offer, s.planted)).symm.trans (congrArg _ (funext fun i => ?_))
    cases (before i).2 <;> rfl
  have signs (v : Fin S.marked → ZMod p) : law (opening (n := S.n r) v) = (unif _).map fun w => opening v w := rfl
  circuit [form, fresh, Law.bind_map, Law.map_map]

end Schedule

namespace Parameters
variable {P : Parameters} (valid : P.Valid)
include valid

theorem Valid.samples_secrets (likely : 0.449 ≤ (unif _).pr P.layout.Balanced) :
    Samples (fun _ : Unit => uniformOn fun alice : Fin P.V → Secrets P.last => P.AlmostBalanced fun i => (alice i).1) (2 ^ 69) := by
  have := valid.few
  have : P.last ≤ 127 := valid.schedule.1
  have half : (law fun (a : Fin (P.V * 2) → Bool) i => a (P.run 0 i)) = unif _ := by
    rw [law, unif_pi, Law.pi_map_comp _ fun _ _ h => (P.run_inj.1 h).1, ← unif_pi]
  have coins : (law fun (alice : Fin P.V → Secrets P.last) i => (alice i).1) = unif _ := by
    rw [law_pi_eq_pi fun _ (s : Secrets P.last) => s.1, law_fst fun b : Bool => b, law_id, ← unif_pi]
  have often := likely.trans (Law.pr_mono _ fun a h => (valid.balanced_iff a).1 h 0)
  rw [pr_unif_comp half, ← pr_unif_comp coins] at often
  have count (a) : P.AlmostBalanced a ↔ |2 * ((Finset.univ.filter fun i => a i).card : ℤ) - P.V| ≤ 2 * P.imbalance := Iff.rfl
  rw [uniformOn_eq_cond (Law.exists_of_pr_pos (unif _) (by linarith))]
  exact (Samples.cond (s := 2 ^ 50) (t := 2 ^ 50) (l := 2 ^ 40) 3 (fun _ => by push_cast; linarith) (by circuit)
    (by circuit [count]) (by circuit)).mono (by norm_num)

theorem Valid.samples_cosets : Samples (fun x : Secrets P.last × Commitment 37 (Fin 4 ⊕ Fin (P.n P.last)) => bobCosets x.1 x.2) (2 ^ 69) := by
  have := valid.short
  have η := circuit_η (last := P.last)
  have span (X : Code 37 (Fin 4 ⊕ Fin (P.n P.last))) (f : Fin 2 → _) (b) (g : Mask (P.n P.last)) :
      Submodule.span F {y | ∃ x ∈ X, ∃ α, y = g.apply (arrange b α (x + ∑ i, α i • f i))} =
        push (signed (after _ g)) ((lengthen X f).restrict (arrangement b)) :=
    (congrArg _ (Set.ext fun _ => mem_final.symm)).trans (Submodule.span_eq _)
  have components {X Y Z W : Type} [Finite X] [Finite Y] [Finite Z] [Nonempty X] [Nonempty Y] [Nonempty Z] (f : X × Y × Z → W) :
      law f = (unif _).map fun y : X × Y × Z => f (y.1, y.2.1, y.2.2) := rfl
  unfold bobCosets
  simp only [↓components, span]
  circuit [arrange, threePairs, Value.first, Value.second]

theorem Valid.samples_sample : Samples (fun x : Secrets P.last × Cosets (P.n P.last) => aliceSample P.ℓ₁ P.ℓ₂ x.1 x.2) (2 ^ 55) := by
  have := valid.short
  have ξ := circuit_ξ (last := P.last)
  circuit [aliceSample, threePairs, Value.first, Value.second]

theorem Valid.circuit_test : HasCirc (fun x : Bool × _ × (Fin P.samples → Sample (P.n P.last)) =>
    decide (∑ i, lee ((x.2.2 i).decrypt (!x.1) x.2.1 / 2) ≤ P.threshold)) (2 ^ 69) := by
  have := valid.short
  have := valid.samples
  circuit [Sample.decrypt]

end Parameters
end EKEX
