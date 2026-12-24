import MerklePuzzles.Merkle.PartyCosts

/-!
# The cost of the reductions in Theorem 9.4

Planting a challenge costs one simulation of the protocol and one call. Only the decoder of Goldreich and Levin makes
many calls.
-/

noncomputable section
namespace MerklePuzzles.Merkle

variable [Scale] [Model] {a c : ℝ} {m : ℕ → ℕ}

/-! ## Planting -/

section
variable {C Z K : ℕ → Type} [∀ N, Stored (C N)] [∀ N, Stored (Z N)] [∀ N, Stored (K N)] [∀ N, Finite (C N)]
  [∀ N, Nonempty (C N)] [Drawable C a] [Param m] [Small m] [∀ N, NeZero (m N)] {f g : ∀ N, C N → Z N}

/-- The test of the hybrid argument draws `n ^ o(1)` samples and makes one call. -/
theorem samples_hybridTest {D : ∀ N, (Fin (m N) → Z N) → Law Bool} (hf : Fast a f) (hg : Fast a g) (hD : Samples a D) :
    Samples a fun N => hybridTest (f N) (g N) (D N) := by
  have := hf.nonneg
  have := hf.input
  have := hf.output
  have both := ((hf.pair hg).times m).call fun N (p : Z N × Fin (m N) × (Fin (m N) → C N)) => p.2.2
  have planted := both.step fun N (challenge, place, _) z t =>
    if t = place then challenge else if t.val < place then (z t).2 else (z t).1
  exact Samples.draw (Ω := fun N => Fin (m N) × (Fin (m N) → C N)) (hD.comp planted)

/-- So does the attacker on one of many samples. -/
theorem samples_oneOfMany [Sized K a] {attacker : ∀ N, (Fin (m N) → Z N) → Law (Fin (m N) → K N)} (hf : Fast a f)
    (cost : Samples a attacker) : Samples a fun N => oneOfMany (f N) (attacker N) := by
  have := hf.nonneg
  have := hf.input
  have := hf.output
  have others := (hf.times m).call fun N (p : Z N × Fin (m N) × (Fin (m N) → C N)) => p.2.2
  have planted := others.step fun N (challenge, place, _) z t => if t = place then challenge else z t
  exact Samples.draw (Ω := fun N => Fin (m N) × (Fin (m N) → C N)) ((cost.comp planted).step fun N p k => k p.2.1)

end

/-! ## Decoding -/

/-- A majority costs as much as there are votes. -/
theorem fast_majority (I : ℕ → Type) [∀ N, Stored (I N)] [∀ N, Numbered (I N)] [∀ N, Fintype (I N)] [Index I]
    [Count I c] : Fast c fun N (votes : I N → ZMod 2) => majority votes := by
  have := Count.nonneg I
  have zeros := Fast.countTrue (a := c) I fun N (votes : I N → ZMod 2) k => votes k = 0
  have ones := Fast.countTrue (a := c) I fun N (votes : I N → ZMod 2) k => votes k = 1
  exact (zeros.pair ones).step fun N _ p => if p.1 < p.2 then (1 : ZMod 2) else 0

variable {ι : ℕ → Type} [∀ N, Stored (ι N)] [∀ N, Numbered (ι N)] [∀ N, Fintype (ι N)] [∀ N, DecidableEq (ι N)]
  [Index ι] [Few ι]

/-- The decoder makes `2 ^ h = n ^ c` calls for each bit. The predictor may have an auxiliary input `z`. -/
theorem samples_decode {Z : ℕ → Type} [∀ N, Stored (Z N)] [Sized Z a] (h : ℕ → ℕ) [Param h] [Small h]
    [calls : Grows (fun N => 2 ^ h N) c] {P : ∀ N, Z N → (ι N → ZMod 2) → Law (ZMod 2)}
    (hP : Samples a fun N (p : Z N × (ι N → ZMod 2)) => P N p.1 p.2) :
    Samples (c + a) fun N z => decode (h N) (P N z) := by
  have := hP.nonneg
  have := calls.nonneg
  have questions : Fast (c + a) fun N (p : Z N × Seed (ι N) (h N)) (q : ι N × (Fin (h N) → ZMod 2)) =>
      (p.1, question p.2 q.1 q.2) :=
    Fast.of_local <| Local.formula
      (fun N p q => (p.1, fun l => p.2.1 l + ∑ k, q.2 k * p.2.2 k l + if l = q.1 then 1 else 0))
      fun N p => funext fun q => Prod.ext rfl (funext fun l => by simp [question, combine, Pi.single_apply])
  have answers : Samples (c + a) fun N z => poll (h N) (P N z) :=
    Samples.draw (Ω := fun N => Seed (ι N) (h N)) ((Samples.each questions hP).step fun N p answers => (p.2, answers))
  have votes : Fast (c + a) fun N (p : (Z N × Poll (ι N) (h N)) × ZMod 2 × (Fin (h N) → ZMod 2)) l I =>
      p.1.2.2 (l, I) - combine p.2 I :=
    Fast.of_local <| Local.formula (fun N p l I => p.1.2.2 (l, I) - (p.2.1 + ∑ k, I k * p.2.2 k)) fun _ _ => rfl
  exact answers.bind (Samples.map Samples.unif (votes.each (fast_majority fun N => Fin (h N) → ZMod 2)))

/-! ## The attackers on an exchange -/

namespace Efficient
variable {A B Q R K : ℕ → Type} [∀ N, Stored (A N)] [∀ N, Stored (B N)] [∀ N, Stored (Q N)] [∀ N, Stored (R N)]
  [∀ N, Stored (K N)] [∀ N, Finite (A N)] [∀ N, Nonempty (A N)] [∀ N, Finite (B N)] [∀ N, Nonempty (B N)]
  {E : ∀ N, Exchange (A N) (B N) (Q N) (R N) (K N)} [Param m] [Small m] [∀ N, NeZero (m N)] (hE : Efficient a E)
include hE

/-- The attacker on one copy costs no more than the attacker on the batch. -/
theorem attackOne {attacker : ∀ N, (Fin (m N) → Q N) × (Fin (m N) → R N) → Law (Fin (m N) → K N)}
    (cost : Samples a attacker) : Samples a fun N => (E N).attackOne (attacker N) := by
  obtain ⟨_, _, _, _, _, _⟩ := hE.sizes
  have := hE.aliceCoins
  have := hE.bobCoins
  have : Drawable (fun N => A N × B N) a := ⟨Samples.unif⟩
  exact samples_oneOfMany (f := fun N => (E N).view) (hE.session.step fun N _ p => p.1)
    (cost.call fun N (z : Fin (m N) → Q N × R N) => (fun t => (z t).1, fun t => (z t).2))

variable {code : ∀ N, K N → ι N → ZMod 2}
  {eve : ∀ N, (Fin (m N) → Q N) × (Fin (m N) → R N × (ι N → ZMod 2) × ZMod 2) → Law Bool}

omit [∀ N, DecidableEq (ι N)] in
/-- The predictor costs no more than Eve. -/
theorem predictor (hcode : Local code) (cost : Samples a eve) :
    Samples a fun N (p : (Q N × R N) × (ι N → ZMod 2)) => (E N).predictor (code N) (eve N) p.1 p.2 := by
  obtain ⟨_, _, _, _, _, _⟩ := hE.sizes
  have := hE.aliceCoins
  have := hE.bobCoins
  have : Drawable (fun N => (A N × B N) × (ι N → ZMod 2)) a := ⟨Samples.unif⟩
  have session := hE.session.call fun N (c : (A N × B N) × (ι N → ZMod 2)) => c.1
  have test : Samples a fun N => hybridTest ((E N).seen (code N) 0) ((E N).seen (code N) 1) (Exchange.listen (eve N)) :=
    samples_hybridTest (session.step fun N c p => (p.1, c.2, 0 + c.2 ⬝ᵥ code N p.2))
      (session.step fun N c p => (p.1, c.2, 1 + c.2 ⬝ᵥ code N p.2))
      (cost.call fun N (z : Fin (m N) → (Q N × R N) × (ι N → ZMod 2) × ZMod 2) =>
        (fun t => (z t).1.1, fun t => ((z t).1.2, (z t).2)))
  exact Samples.draw (Ω := fun _ => ZMod 2) <|
    (test.call fun N (p : ((Q N × R N) × (ι N → ZMod 2)) × ZMod 2) => (p.1.1, p.1.2, p.2)).step
      fun N p accepted => if accepted then p.2 - 1 else p.2

/-- The attacker who finds a key costs `2 ^ h = n ^ c` times as much. -/
theorem attackKey {uncode : ∀ N, (ι N → ZMod 2) → K N} (hcode : Local code) (huncode : Local uncode)
    (cost : Samples a eve) (h : ℕ → ℕ) [Param h] [Small h] [calls : Grows (fun N => 2 ^ h N) c] :
    Samples (c + a) fun N => (E N).attackKey (code N) (eve N) (uncode N) (h N) := by
  obtain ⟨_, _, _, _, _, _⟩ := hE.sizes
  have := calls.nonneg
  have : Sized (fun N => Q N × R N) a := Sized.infer
  have decoded := samples_decode h (P := fun N => (E N).predictor (code N) (eve N)) (hE.predictor hcode cost)
  exact decoded.step fun N _ w => uncode N w

end Efficient
end MerklePuzzles.Merkle
