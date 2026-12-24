import Vrf.Symmetric.ManyCrate.Proof.Bytes
import Vrf.Symmetric.ManyCrate.Witness.Joined
import Vrf.Symmetric.Written.Witness.Quantum
/-! # The bounds on bytes for two owners, at attackers that act -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Common Vrf.Core Vole Qrom Quantum AsconVrf Fintype
open Cipher (Dg Pt quantumErr npHide nvHide ideal)
theorem card_dg : card Dg = 2 ^ 256 := by simp [Dg]
set_option exponentiation.threshold 400
/-- A layer on a hash of the second owner's key as bytes, a layer on the permutation, and a request to each owner. -/
def twoCalls (s : Size) : FoeOn s (str : Dg → Bytes) 2 := ⟨oneSlot, Pi.single 0 1, fun k =>
  .layer {0} (fun _ => .ask (.inl (.inl (outer (k 1).1))) .ret) <| .layer {0} (fun _ => .ask (.inr (true, 0)) fun _ => .ret 0) <|
    .ask (.inl (.inr (.act (.prove 0 (0 : Dg) ())))) fun _ => .ask (.inl (.inr (.act (.prove 1 (1 : Dg) ())))) fun r => .ret (r.1 = none)⟩
/-- The same layers, a request to the first owner and a challenge at the second. -/
def twoTests (s : Size) : TesterOn s (str : Dg → Bytes) 2 := ⟨oneSlot, Pi.single 0 1, fun k =>
  .layer {0} (fun _ => .ask (.inl (.inl (outer (k 1).1))) .ret) <| .layer {0} (fun _ => .ask (.inr (true, 0)) fun _ => .ret 0) <|
    .ask (.inl (.inr (.inl (.act (.prove 0 (0 : Dg) ()))))) fun _ => .ask (.inl (.inr (.inr (1, (0 : Dg))))) fun r => .ret (r = none)⟩
/-- At each set, for two owners and inputs of 32 bytes, both attackers meet all premises and fail smaller counts, and the five
bounds read as written here. -/
def BytesApplied : Prop := ∀ s : Size, ∃ (_ : Fintype (Pt (P s Dg))) (_ : Fintype (St Dg)),
  let u := setting s; let C := writing s (str : Dg → Bytes); let U := (crate Dg u).lasting 2 false true; let μ := (unif Dg).map str
  let L := C.player (back s str) U (Hashes.law s) Prop; let L' := C.tester (back s str) U (Hashes.law s)
  let A := solved (both Ascon.P) (twoCalls s); let T := solved (both Ascon.P) (twoTests s)
  let δ := (C.sim (back s str) U (Hashes.law s) (own s Dg) (Kept.law s Dg) (Owners.honestly Dg u 2)).delta (world s) (fun _ => μ) A.shadow
  let adv := |((scheme s (str : Dg → Bytes)).system U).pseudorandom (world s) (fun _ => μ) T.shadow|
  let G := Owners.probed Dg u 2; let S := Owners.probedOn Dg u 2; let W := work 2 4 (2561 + 4 * nvHide (params Dg u) : ℕ)
  let root B := √(9 * (G.chance (aesWorld Dg u) (G.predicts 3) (Owners.predictor 2 B) +
    quantumErr (params Dg u) 2 2 (work 2 2 (2560 + 2 * npHide (params Dg u) : ℕ))))
  let γ (B : Owners.Caller Dg u 2) := S.chance (beside (aesWorld Dg u) (.fixed (both Ascon.P))) (S.predicts 3) (Owners.predictorOn B 2) -
    S.chance (idealWorld expand Dg (ideal _)) (S.predicts 3) (Owners.predictorOn B 2)
  let fig B := √(9 * (499 * W / 2 ^ 128 + (1 / 2 ^ 54 + 1 / 2 ^ 63) + γ B))
  let B := within (passingLayer Perm L) (twoCalls s)
  let B' := Owners.TesterOn.answering (In := Dg) (u := u) (within (passingLayer Perm L') (twoTests s))
  (¬ Fits oracles messages 1 2 0 2 (twoCalls s) ∧ ¬ Fits oracles messages 2 1 0 2 (twoCalls s) ∧
    ¬ Fits oracles messages 2 2 0 1 (twoCalls s) ∧ ¬ Fits oracles messages 2 2 0 1 (twoTests s)) ∧ W ≤ 2 ^ 31 ∧
  δ ≤ root (within L A) + 5 / 2 ^ 128 ∧
  adv ≤ root (Owners.answering (within L' T) true) + root (Owners.answering (within L' T) false) + 10 / 2 ^ 128 ∧
  δ ≤ fig B + 5 / 2 ^ 128 ∧ δ ≤ 1 / 2 + √(9 * γ B) + 5 / 2 ^ 128 ∧ adv ≤ fig (B' true) + fig (B' false) + 10 / 2 ^ 128
attribute [local irreducible] nvHide npHide in
theorem bytesApplied : BytesApplied := fun s => by
  obtain ⟨f, e, -⟩ := met s
  let _ := Fintype.ofFinite (St Dg); let _ := Fintype.ofFinite (Pt (P s Dg))
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro u C U μ L L' A T δ adv G S W root γ fig B B'
  have m : Quantum.mass (S := oneSlot) (Pi.single 0 1) = 1 := by
    rw [Quantum.mass, Finset.sum_eq_single 0 (fun b _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]; simp
  let k₀ : (users s (str : Dg → Bytes) 2).Pub := fun _ => ⟨key 0, length_key 0⟩
  have hA : Fits oracles messages 2 2 0 2 (twoCalls s) := ⟨⟨m, fun k => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, one_le_two, one_le_two,
    fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun k => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  have hT : Fits oracles messages 2 2 0 2 (twoTests s) := ⟨⟨m, fun k => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, one_le_two, one_le_two,
    fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun k => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  have sA : Fits Sum.isLeft Sum.isRight 2 2 0 2 A := ⟨⟨m, fun k => caps_solve _ (hA.1.2 k)⟩, fun k => calls_solve _ (hA.2 k)⟩
  have sT : Fits Sum.isLeft Sum.isRight 2 2 0 2 T := ⟨⟨m, fun k => caps_solve _ (hT.1.2 k)⟩, fun k => calls_solve _ (hT.2 k)⟩
  have no {P : Prop} (h : 1 ≤ 0) : P := absurd h (by decide)
  have v1 : (nvHide (params Dg u) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast crate_calls Dg u (setting_crate s)
  have w : W ≤ 2 ^ 31 := (work_le 2 4 _ (by norm_num) (by positivity)).2.trans (by push_cast; linarith)
  have eW : Owners.idealWork Dg (setting s) 2 2 2 0 2 = W := by
    have g (v : ℕ) : work (2 : ℕ) (max ((2 : ℕ) : ℝ) (2 + 2 : ℕ)) (0 + 1280 * 2 + 2 * (2 * v) + 1 : ℕ) = work 2 4 (2561 + 4 * v : ℕ) := by
      rw [show 0 + 1280 * 2 + 2 * (2 * v) + 1 = 2561 + 4 * v by omega, show max ((2 : ℕ) : ℝ) (2 + 2 : ℕ) = 4 by norm_num,
        Nat.cast_ofNat]
    exact g _
  have z : ((2 : ℕ) : ℝ) * card Dg / 2 ^ 320 = 1 / 2 ^ 63 := by
    rw [card_dg]; push_cast; norm_num
  have k : Owners.keyErr 2 = 5 / 2 ^ 128 := by norm_num [Owners.keyErr]
  have k2 : (2 : ℝ) * (5 / 2 ^ 128) = 10 / 2 ^ 128 := by norm_num
  have D : 4 * ((2 : ℕ) : ℝ) + 1 = 9 := by norm_num
  obtain ⟨-, a, b⟩ := manyQuantum s Dg str 2 2 2 0 2 str_injective 2 two_pos
  obtain ⟨c, d⟩ := manyJoined s Dg str 2 2 2 0 2 str_injective (by norm_num) (32, 54) (by simp) (by norm_num) (by rw [eW]; linarith)
  have a := (a A sA).2; have b := (b T sT).2; have c := (c _ hA).2; have d := (d _ hT).2
  simp only [Owners.root, eW, z, k, k2, D] at a b c d
  simp only [Nat.cast_ofNat, zero_add] at a b
  exact ⟨⟨fun h => no (h.1.2 k₀).2.2.2.2.1, fun h => no (h.1.2 k₀).2.2.2.2.2.1, fun h => no ((h.2 k₀).2 (none, ())).1,
    fun h => no ((h.2 k₀).2 (none, ())).1⟩, w, a, b, c.1, c.2 (by linarith) (by norm_num), d⟩
end Vrf.Symmetric.Coded
