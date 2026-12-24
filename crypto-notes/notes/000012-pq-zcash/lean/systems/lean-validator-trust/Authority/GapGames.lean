import Validator.Statement
/-! The four terms of gaps as advantages in games on H and AES alone. The secrets are bound in the games, and no distinguisher names them. -/
open Classical
namespace ByteValidator
noncomputable section

/-! ## Games, apart from the ledger. D decides from its own coins x and one challenge word for each index. -/
section
variable {Ω ι K M R : Type} [Fintype Ω] [Fintype ι] [Fintype K] [Fintype R]
/-- The words are values of f, each under its own fresh key, on messages chosen from x; or they are uniform. -/
def Keyed (f : K → M → R) (msg : Ω → ι → M) (D : Ω → (ι → R) → Prop) : ℝ := Pr fun z : Ω × (ι → K) => D z.1 fun i => f (z.2 i) (msg z.1 i)
def Blank (D : Ω → (ι → R) → Prop) : ℝ := Pr fun z : Ω × (ι → R) => D z.1 z.2
/-- The advantage against f as a one-time PRF, and against f as a generator, at many keys. -/
def Prf (f : K → M → R) (msg : Ω → ι → M) (D : Ω → (ι → R) → Prop) : ℝ := |Keyed f msg D - Blank D|
def Prg (f : K → R) (D : Ω → (ι → R) → Prop) : ℝ := Prf (fun k (_ : Unit) => f k) (fun _ _ => ()) D
/-- E is decided by reading at most n words, each chosen from those before. -/
inductive Reads : ℕ → ((ι → R) → Prop) → Prop
  | stop (n) (b : Prop) : Reads n fun _ => b
  | read {n} (i) (E : R → (ι → R) → Prop) : (∀ a, Reads n (E a)) → Reads (n + 1) fun y => E (y i) y
/-- E holds when one of at most n listed words is among at most n guesses. -/
def Guesses {m : ℕ} (n : ℕ) (E : (ι → Wd m) → Prop) : Prop :=
  ∃ (A : List ι) (B : List Str), A.length ≤ n ∧ B.length ≤ n ∧ ∀ y, E y ↔ ∃ i ∈ A, (y i).1 ∈ B
end

/-! ## The functions under test -/
theorem le_count : ∀ k n, (le k n).length = k
  | 0, _ => rfl
  | k + 1, _ => congrArg (· + 1) (le_count k _)
theorem H_count (s) : (H s).length = 64 := xof_len ..
theorem region_count (tk i) {n} (h : n ≤ 408) : (region tk n i).length = n := xof_len ..
/-- The tape of a press: symbols, key, salts; the tape that H expands from tk. -/
abbrev Fields := Wd 24426 × Wd 32 × (Fin 1024 → Wd 32)
def tapeOf (tk : Wd 32) : Fields := (⟨(List.range 69).flatMap (region tk 354), by simp [List.length_flatMap, region_count]⟩,
  ⟨region tk 32 8192, region_count _ _ (by decide)⟩, fun p => ⟨(region tk (32 * (p % 4 + 1)) (4096 + p / 4)).drop (32 * (p % 4)), by
    rw [List.length_drop, region_count _ _ (by omega)]; omega⟩)
/-- H behind a 32-byte prefix, whole and on 60 bytes. -/
def h64 (κ : Wd 32) (m : Str) : Wd 64 := ⟨H (κ ++ m), H_count _⟩
def h60 (κ : Wd 32) (m : Str) : Wd 60 := ⟨(H (κ ++ m)).take 60, by simp [H_count]⟩
/-- AES-256 on three fixed blocks, less the last byte. -/
def aes3 (z : Wd 32) : Wd 47 := ⟨((List.range 3).flatMap fun j => aes z (blk j)).take 47, by simp [List.length_flatMap]⟩

/-! ## The distinguishers: each runs the whole game once, with the challenge put in one place of the device -/
/-- The tree with the digest in all its marks set to s. -/
def Q.shade {α : Type} (s : Str) : Q α → Q α
  | .done a => .done a
  | .ask p n k => .ask p (n.map ({· with shade := s})) fun a => (k a).shade s
namespace World
variable {W : Warden} {U : ℕ} (X : World W U)
/-- All coins of the game: V's, keys, coins by request, G's answers. -/
abbrev Coins := Coin × (Fin U → Wd 32 × Wd 32 × Wd 47) × (Req U → Luck) × Tape X.T
variable (x : X.Coins)
/-- E holds in the play of avg on the words Y and the device D h. -/
def sees (E : Play W.1 U → Tape X.T → Prop) (Y : Fin U → Str) (D : Str → Req U → (List Str → Q (Out W.1)) → Q (Out W.1)) : Prop :=
  let P : Play W.1 U := ⟨x.1, Y, .ask [] none fun _ => X.Z.play (·.u.elim0) fun ⟨h, A⟩ =>
    (A Y).play (D h) fun (c, fl, B) => (B x.1).play (D h) fun o => .done ⟨c, fl, o.1, o.2⟩⟩; E P (P.eff x.2.2.2)
/-- The words of the keys in x; the device in mode n on those keys, with the coins L. -/
def words (u : Fin U) : Str := vk (x.2.1 u).1
def dev {α : Type} (n : ℕ) (h : Str) (q : Req U) (L : Luck) : (List Str → Q α) → Q α :=
  press (W.dev h) n h (x.2.1 q.u).1 (x.2.1 q.u).2.1 (X.words x q.u) L q
/-- The matrix that the first part of the program picks; the column at place p of request q; the root string of mode 3. -/
def hm : Str := match (Q.ask [] none fun _ => X.Z.play (·.u.elim0) .done).go (.ofFn x.2.2.2) fun _ => none with | .done z => z.1 | _ => []
def col (q : Req U) (p : ℕ) : Str := ((W.dev (X.hm x)).core (x.2.1 q.u).1 q.k (x.2.2.1 q).sy).1 p
def root (q : Req U) : Str := let lv := (List.range 1024).map fun p => H (frame 28 0 ((x.2.2.1 q).salt (.ofNat _ p) ++ X.col x q p))
  frame 31 (5 * 2 ^ 40) (lk (X.hm x) q.k (X.words x q.u) ++ (List.range 64).flatMap (tn 29 (lv[·]!) 4))
/-- What follows the prefix: in a leaf, and in the digest never shown. -/
def leafMsg (i : Req U × Fin 1024) : Str := (frame 28 0 (zero 32 ++ X.col x i.1 i.2)).drop 32
def shadeMsg (q : Req U) : Str := (two 30 (q.g * 2 ^ 36 + 2 ^ 32) (zero 32 ++ q.m) (H (X.root x q))).drop 32
/-- Theft in mode 2 on the tapes t; in mode 4 on the leaves y; in mode 6 on the words y; Shade in mode 3 on the digests y. -/
def onTapes (t : Req U → Fields) : Prop := X.sees x Play.Thf (X.words x) fun h q =>
  X.dev x 2 h q {x.2.2.1 q with sy := (t q).1, key := (t q).2.1, salt := (t q).2.2}
def onLeaves (y : Req U × Fin 1024 → Wd 64) : Prop := X.sees x Play.Thf (X.words x) fun h q =>
  X.dev x 4 h q {x.2.2.1 q with leaf := fun p => y (q, p)}
def onWords (y : Fin U → Wd 47) : Prop := X.sees x Play.Thf (fun u => (y u).1 ++ [0]) fun h q =>
  press (W.dev h) 6 h [] [] ((y q.u).1 ++ [0]) (x.2.2.1 q) q
def onShades (y : Req U → Wd 60) : Prop := X.sees x Play.Shade (X.words x) fun h q e =>
  ((X.dev x 3 h q (x.2.2.1 q) .done).shade (y q)).bind e
end World

/-- Each chance in gaps is one side of a game. So gaps is a sum of advantages, but for Shade, whose chance on uniform digests is
at most T²/2^480. The distinguishers read tapes and leaves at T/15 requests at most, and Shade is a guess at T digests in T tries. -/
def GapGames (W : Warden) : Prop := ∀ U (X : World W U),
  (X.thf 1 = Keyed (fun k (_ : Unit) => tapeOf k) (fun _ _ => ()) X.onTapes ∧ X.thf 2 = Blank X.onTapes ∧
    X.pr 3 Play.Shade = Keyed h60 X.shadeMsg X.onShades ∧ X.thf 3 = Keyed h64 X.leafMsg X.onLeaves ∧ X.thf 4 = Blank X.onLeaves ∧
    X.thf 5 = Keyed (fun k (_ : Unit) => aes3 k) (fun _ _ => ()) X.onWords ∧ X.thf 6 = Blank X.onWords) ∧
  X.gaps = Prg tapeOf X.onTapes + 2 * Keyed h60 X.shadeMsg X.onShades + Prf h64 X.leafMsg X.onLeaves + Prg aes3 X.onWords ∧
  X.gaps ≤ Prg tapeOf X.onTapes + 2 * (Prf h60 X.shadeMsg X.onShades + X.T ^ 2 / 2 ^ 480) + Prf h64 X.leafMsg X.onLeaves + Prg aes3 X.onWords ∧
  ∀ x, Reads (X.T / 15) (X.onTapes x) ∧ Reads (X.T / 15) (fun y : Req U → Fin 1024 → Wd 64 => X.onLeaves x fun i => y i.1 i.2) ∧
    Guesses X.T (X.onShades x)
end
end ByteValidator
