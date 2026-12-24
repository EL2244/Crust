import Vrf.Symmetric.Rows.Statement.Table
/-! # The rows that a fixed primitive keys, from a tester to the games of sections 4 and 7 (designs/d-symmetric/proofs.md, section 6)

A tester may call the primitive as an oracle, and the reductions pass these calls on. One player X serves two games: at the primitive
itself it bounds the tester's advantage, and at an ideal primitive its chance is bounded. The assumption is that the two chances are
close. The tester makes u calls of the proof's oracles, n requests, l challenges, h calls of H′, w of the row's hashes and p of the primitive. -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Vole AsconVrf
variable {G Z : Type} {RG : G → Type} {V : Z → Type} {t : ℕ}

/-- The row beside further oracles, which it does not call. -/
@[reducible] def Row.beside {m : ℕ} (R : Row RG m) (V : Z → Type) : Row (Two RG V) m :=
  { R with
    keygen := left R.keygen, read := fun pk => left (R.read pk), point := fun pk x => left (R.point pk x)
    plain := ⟨fun pk => Hop.noDraw_via (R.plain.1 pk) fun _ _ => trivial, fun pk x => Hop.noDraw_via (R.plain.2 pk x) fun _ _ => trivial⟩ }
@[reducible] def Direct.beside (R : Direct RG t) (V : Z → Type) : Direct (Two RG V) t := { R.toRow.beside V with offset := R.offset, head := R.head }
/-- With hashed trees, the listing game at the primitive g bounds the tester's advantage. For the same player
the game in the ideal world I is bounded by ε, at the player's hashes, values, early guesses and listed keys. -/
def Bridge (R : Direct RG t) (C : Circuits R) (d : ℕ) (ρ : (x : G) → PMF (RG x)) (g : (z : Z) → V z) (y₀ : R.Val) (r : ℕ)
    (game : Env _ (Two RG V) → ((R.beside V).keyed R.offset).values.guessing.Player (List Blk) → ℝ) (I : Env _ (Two RG V))
    (ε : (p h n g m : ℕ) → ℝ → Prop) : Prop :=
  let R' := R.beside V; let E := beside (.random ρ) (.fixed g)
  ∀ Γ β c b z s, Priced Γ d c b z → 256 ≤ 8 * c * Γ.τ → ∀ A u n l h w p, Asks A u n → Also A Sum.isLeft l h w → Also A Sum.isRight l h p →
    let L := R'.lean Γ (C Γ.K β) d c z (.derived s) 1; let N : ℝ := u + 2 * n * nv L.S L.R; let X := R'.leanLister Γ (C Γ.K β) d c z _ y₀ A
    ((R'.frame _).user (R'.leanSystem Γ (C Γ.K β) d c z (.derived s)) _).pseudorandom (R'.outer (Nizk.rom E Pt.law)) (fun _ => unif _) A ≤
      game E X + 1 / 2 ^ 128 + n * L.faker.stuck + 4 * N ^ 2 / 2 ^ 256 ∧ ε p (w + 2 * r + u + n) (n + l) h u (game I X)
/-- Random oracles, and a fixed function as an oracle whose answers are certain. -/
def withFixed (ρ : (x : G) → PMF (RG x)) (g : (z : Z) → V z) : (c : G ⊕ Z) → PMF (Two RG V c) | .inl x => ρ x | .inr z => .pure (g z)
/-- The same with AES trees, whose ciphers are ideal and independent of the primitive. -/
def AesBridge (R : Direct RG t) (C : Circuits R) (d : ℕ) (ρ : (x : G) → PMF (RG x)) (g : (z : Z) → V z) (y₀ : R.Val) (r : ℕ)
    (game : Env _ (Two RG V) → ((R.beside V).keyed R.offset).values.guessing.Player (List Blk) → ℝ) (I : Env _ (Two RG V))
    (ε : (p h n g m : ℕ) → ℝ → Prop) : Prop :=
  ∀ (u : Setting) ν, let P := (R.beside V).params u (C _ u.toK) d; P.Ok → u.G.Exact → 0 < ν → Finite R.In → Finite u.Lane →
    ∀ A q n l h w p, Asks A q n → Also A Sum.isLeft l h w → Also A Sum.isRight l h p → let X := (R.beside V).aesLister u (C _ u.toK) d ν y₀ A
    (((R.beside V).frame _).user ((R.beside V).aesSystem u (C _ u.toK) d) _).pseudorandom
      ((R.beside V).outer (beside (.random (withFixed ρ g)) (Cipher.ideal P))) (fun _ => unif _) A ≤
      game (beside (.random ρ) (.fixed g)) X + Cipher.hideErr₂ P ν q n ∧
    ε p (w + 2 * r + q + n) (n + l) (h + q) (2 * ν * (q + n * Cipher.nv P)) (game I X)
/-- **The AES-mode VRF.** The count q covers all calls, requests and guesses. -/
def ModeBridge : Prop := ∀ In : Type, let C : Circuits (Aes.aesMode In) := fun K _ _ _ => Aes.aesModeCircuit K
  let I := beside (.random (modeLaw In)) (idealCipher _ _)
  let ε (p h n g m : ℕ) (x : ℝ) := ∀ q : ℕ, p + h + n + g + m ≤ q → q ≤ 2 ^ 120 → x ≤ 2.04 * q / 2 ^ 128 + q ^ 3 / 2 ^ 386
  Bridge _ C 15 (modeLaw In) aesBoth (0 : Blk) 2 (modeOn In).listing I ε ∧ AesBridge _ C 15 (modeLaw In) aesBoth (0 : Blk) 2 (modeOn In).listing I ε
/-- **Ascon's 128-bit form.** -/
def ShortBridge : Prop := ∀ In : Type, let C : Circuits (Ascon128.short In) := fun K _ _ _ => Ascon128.shortCircuit In K
  let I := beside (.random fun _ => unif _) (idealPerm _)
  let ε (u h n g m : ℕ) (x : ℝ) := let W : ℝ := h + n + 2
    x ≤ (2 * u + m) / 2 ^ 128 + n.choose 2 / 2 ^ 192 + (W ^ 2 + g + (u + n + 1) * (2 * u + 2 * n + W)) / 2 ^ 320 + W ^ 3 / 2 ^ 384
  Bridge _ C 9 (fun _ => unif _) (both Ascon.P) (0 : Ascon128.Block) 1 (shortOn In).listing I ε ∧
  AesBridge _ C 9 (fun _ => unif _) (both Ascon.P) (0 : Ascon128.Block) 1 (shortOn In).listing I ε
/-- **The AES-sum VRF with AES trees, down to AES as a pseudorandom permutation.** The distinguisher tests 2 ν keys for each call. -/
def SumAesSecret : Prop := ∀ (In : Type) (x : In) (u : Setting) ν, let R := Aes.aesSum In; let C := Aes.aesSumCircuit (In := In) u.G.K
  let P := R.params u C 15; P.Ok → u.G.Exact → 0 < ν → Finite In → Finite u.Lane → ∀ B (q v h n l Q : ℕ), Asks B q n → Also B Sum.isRight l h v →
  n + l ≤ 2 ^ 64 → v + q + 2 * n + l + 1 ≤ Q → h + q ≤ Q → Q ≤ 2 ^ 126 →
  ((R.frame _).user (R.aesSystem u C 15) _).pseudorandom (R.outer (beside (.random (sumLaw In)) (Cipher.ideal P))) (fun _ => unif _) B ≤
    prp (sumSetting In).world (sumSetting In).aes (sumLister In x (2 * ν * (q + n * Cipher.nv P)) (R.aesLister u C 15 ν 0 B)) +
      10 * Q / 2 ^ 128 + Cipher.hideErr₂ P ν q n
end Vrf.Symmetric.Rows
