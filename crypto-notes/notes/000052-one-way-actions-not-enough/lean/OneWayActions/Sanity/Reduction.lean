import OneWayActions.Sanity.BlackBoxes
import OneWayActions.Sanity.Circuits
import OneWayActions.ZeroKnowledge.Orbits
import Shared.LinearAlgebra.GrowthTactic

/-!
# A black-box construction that does exist

Encryption can be built from encryption. The scheme just calls the boxes, but the proof of security is a real reduction: it
fixes the eavesdropper's coins and makes a circuit that calls her. So the notion that we rule out can be met.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Filter Oracle

variable {O : Oracle}

/-- Laws that circuits cannot tell apart are not told apart by a machine. -/
theorem Oracle.Efficient.advantage_le {α : Type} [Coded α] {p c : α → ℕ} {test : ∀ a, Str (p a) × Str (c a) → F2}
    (h : O.Efficient test) (hp : PTime enc p) (hc : PTime enc c) :
    ∃ d : ℕ, ∀ a, ∀ S ≥ (codeLength a + 1 : ℝ) ^ d, ∀ μ ν, O.HardToDistinguish S μ ν →
      μ.pr (test a · = 1) - ν.pr (test a · = 1) ≤ 1 / S := by
  let onStrings (a : α) (x : Str (p a + c a)) : Str 1 := fun _ =>
    test a (fun i => x (Fin.castAdd _ i), fun i => x (Fin.natAdd _ i))
  have call := h.call (e := ext enc fun a => Str (p a + c a)) (n := fun q => q.1)
    (x := fun q => (fun i => q.2 (Fin.castAdd _ i), fun i => q.2 (Fin.natAdd _ i))) ptree_ext (PTime.oTime (by ptime))
  have efficient : O.Efficient onStrings := efficient_iff.2 (call.apply (γ := fun _ => Str 1) fun _ b _ => b)
  obtain ⟨d, circuits⟩ := efficient.hasCircuit (hp.addNat hc).polyTime
  refine ⟨d, fun a S large μ ν hard => (le_abs_self _).trans ?_⟩
  obtain ⟨A, circuit, computes⟩ := circuits a S large
  have output (v : Str (p a) × Str (c a)) : A (bitsOf (Fin.append v.1 v.2)) ⟨0, ()⟩ = true ↔ test a v = 1 := by
    rw [computes]
    change decide (onStrings a (Fin.append v.1 v.2) 0 = 1) = true ↔ _
    simp only [onStrings, Fin.append_left, Fin.append_right, decide_eq_true_eq]
  simpa only [Law.pr_map, ← output] using hard.append _ (MapInSize.reindex circuit fun _ : Unit => ⟨0, ()⟩)

/-- Coins do not help, since the best ones can be wired in. -/
theorem Oracle.Draws.advantage_le {p c : ℕ → ℕ} {eve : (Σ n, Str (p n) × Str (c n)) → Law F2} (h : O.Draws eve)
    (hp : PTime enc p) (hc : PTime enc c) :
    ∃ size : ℕ → ℕ, PBound enc size ∧ ∀ n, ∀ S ≥ (size n : ℝ), ∀ μ ν, O.HardToDistinguish S μ ν →
      (μ.ex fun v => (eve ⟨n, v⟩).pr (· = 1)) - (ν.ex fun v => (eve ⟨n, v⟩).pr (· = 1)) ≤ 1 / S := by
  obtain ⟨r, guess, hr, efficient, same⟩ := OSample.exists_common_coins (e := enc)
    (f := fun n (v : Str (p n) × Str (c n)) => eve ⟨n, v⟩) (draws_iff.1 h) (by ptime)
  have parameter : PTime enc fun a : Σ n, Str (r n) => a.1 := PTree.self.fst
  have coins : PTime enc fun a : Σ n, Str (r n) => a.2 := PTree.self.snd
  replace efficient : O.Efficient guess := efficient_iff.2 efficient
  have call := efficient.call (e := ext enc fun a : Σ n, Str (r n) => Str (p a.1) × Str (c a.1)) (n := fun q => q.1.1)
    (x := fun q => (q.2, q.1.2)) parameter.weaken (PTime.oTime (by ptime))
  have fixed : O.Efficient fun (a : Σ n, Str (r n)) (v : Str (p a.1) × Str (c a.1)) => guess a.1 (v, a.2) :=
    efficient_iff.2 call
  obtain ⟨d, small⟩ := fixed.advantage_le (hp.pull _ parameter) (hc.pull _ parameter)
  obtain ⟨b, bounded, short⟩ : Bounded enc fun n => Str (r n) := by ptime
  refine ⟨fun n => ((enc n).size + b n + 2) ^ d, ((PBound.size.add bounded).add (.const 2)).pow d,
    fun n S large μ ν hard => ?_⟩
  obtain ⟨ρ, best⟩ := (unif (Str (r n))).exists_ex_le fun ρ =>
    (μ.pr fun v => guess n (v, ρ) = 1) - ν.pr fun v => guess n (v, ρ) = 1
  have length : codeLength (⟨n, ρ⟩ : Σ n, Str (r n)) + 1 ≤ (enc n).size + b n + 2 := by
    rw [codeLength_eq]
    exact Nat.add_le_add_right (Nat.add_le_add_left (short n ρ) _) 2
  refine le_trans (le_of_eq ?_)
    (best.trans (small ⟨n, ρ⟩ S (le_trans (by exact_mod_cast Nat.pow_le_pow_left length d) large) μ ν hard))
  simp only [same, Law.ex_sub]
  congr 1 <;> exact Law.ex_comm _ _ _

/-- **Encryption has a fully black-box construction from encryption.** -/
theorem givesPublicKeys_of_encryption {p s c : ℕ → ℕ} (hp : PolyTime p) (hs : PolyTime s) (hc : PolyTime c)
    (generate : Randomized fun n => Str (p n) × Str (s n)) (encrypt : Randomized fun x : Σ n, Str (p n) × F2 => Str (c x.1))
    (decrypt : ∀ n, Str (s n) × Str (c n) → Option F2) :
    let E (n : ℕ) : Encryption (Str (p n)) (Str (s n)) F2 (Str (c n)) :=
      ⟨law (generate.run n), fun key bit => law (encrypt.run ⟨n, key, bit⟩), fun key y => decrypt n (key, y)⟩
    GivesPublicKeys [boxOf generate.run, boxOf encrypt.run, boxOf decrypt] fun O n S =>
      (E n).Correct 0.02 ∧ O.HardToDistinguish S ((E n).view fun _ => 1) ((E n).view fun _ => 0) := by
  intro E
  replace hp := hp.ptime
  replace hs := hs.ptime
  replace hc := hc.ptime
  have parameter : PTime enc fun x : Σ n, Str (p n) × F2 => x.1 := PTree.self.fst
  have short : Bounded enc fun n => Str (c n) := by ptime
  refine .inr ⟨p, s, c, E, ⟨_, _, generate.few, (join_computes (.head _)).trans (efficient_boxOf (by ptime)), fun _ => rfl⟩,
    ⟨_, _, encrypt.few, (join_computes (.tail _ (.head _))).trans (efficient_boxOf (short.pull _ parameter)), fun _ => rfl⟩,
    (join_computes (.tail _ (.tail _ (.head _)))).trans (efficient_boxOf (f := decrypt) (by ptime)), ?_⟩
  -- A harmless eavesdropper has an exponentially small advantage.
  rintro _ ⟨eve, coins, few, rfl, γ, pos, hard⟩
  obtain ⟨size, polynomial, advantage⟩ :=
    (draws_guess (boxes := [boxOf generate.run, boxOf encrypt.run, boxOf decrypt]) eve few).advantage_le hp hc
  obtain ⟨d, le⟩ := polyBounded_of_pbound polynomial
  have large : ∀ᶠ n : ℕ in atTop, ((n ^ d + d : ℕ) : ℝ) ≤ 2 ^ (γ * n) := by growth
  have fifty : ∀ᶠ n : ℕ in atTop, (50 : ℝ) ≤ 2 ^ (γ * n) := by growth
  refine Eventually.frequently ?_
  filter_upwards [hard, large, fifty] with n ⟨correct, alike⟩ large fifty
  have small := (advantage n _ ((Nat.cast_le.2 (le n)).trans large) _ _ alike).trans
    (one_div_le_one_div_of_le (by norm_num) fifty)
  have other (μ : Law F2) : μ.pr (· = 0) = 1 - μ.pr (· = 1) := (μ.pr_congr (by decide)).trans (μ.pr_not _)
  refine ⟨correct, ?_⟩
  simp only [ex_unif_F2, other, Law.ex_sub, Law.ex_const]
  linarith

end OneWayActions
