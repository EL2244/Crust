import Mathlib.Tactic.DeriveFintype
import Validator.Statement
import Authority.ApprovalTables.Sig
/-! Who may spend. The conventions of the supply statement hold here too, for the device's code as for V's.
Plans: a mined form does what its txid and its words a_g say, though all keys be known. Theft: a note leaves an account only under a txid
that t of its places approved or could approve. Keys are uniform, fixed first, never revealed; a press logs (key, txid).
Four terms are UNVALUED: each is the advantage of the program that runs the whole game, in a stated game, at all requests or keys at once:
modes 1, 2 and 3, 4 and Shade: H behind uniform 32-byte prefixes (tk; salts; key') that press reads nowhere else; modes 5, 6: AES-256 on
three fixed blocks, under keys z read nowhere else, against uniform words. That program's time holds V's and the worst time of W.dev's code;
the finder's holds that of W.apps. Shade is a chance: the advantage plus T²/2^480.
A fifth, slack, depends on the net's matrix hm = G(pid) alone; its mean over hm is bounded (so: times the nets tried).
Not modelled: seeds (z, tn come from G on a secret seed), what a device tests and shows before it logs, other programs that read z or tn, faults,
keys revealed at will, clear coins (those on an account too), finding one's notes.
That press in mode 0, on W.dev and W.hm, matches the device's code is tested, not proved. -/
open Finset Classical
namespace ByteValidator
noncomputable section
instance (n : ℕ) : Fintype (Wd n) := inferInstanceAs (Fintype (List.Vector Byte n))
deriving instance Fintype for Req
instance : Fintype Luck := let _ : Fintype (Fin 3 → Ans) := inferInstance; set_option synthInstance.maxSize 999 in derive_fintype% _
/-- A port on some word Y u also opens on a true key, or on another word. -/
def Slack {U : ℕ} (hm : Str) (Y : Fin U → Str) : Prop := ∃ u k k', k.length = 32 ∧ k'.length = 32 ∧
  ((∃ z, z.length = 32 ∧ lk hm k (Y u) = lk hm k' (vk z)) ∨ ∃ u' ≠ u, lk hm k (Y u) = lk hm k' (Y u'))
/-- The tree after the answers l; a repeated point hears its first answer. -/
def Q.go {α : Type} : List Ans → Q α → Log → Q α
  | a :: l, .ask p _ k, g => let y := (g p).getD a; go l (k y) fun x => if x = p then some y else g x
  | _, t, _ => t
/-- The net, V's files and coins, the public words of the keys, the tree of all parties. -/
structure Play (W : Warden) (U : ℕ) where
  (c : Cfg) (files : W.Files) (r : Coin) (Y : Fin U → Str) (t : Q (List Str × Claims))
namespace Play
variable {W : Warden} {U T N : ℕ} (P : Play W U) (ω : Tape T) (τ : Fin N → Tape T) (b : Bool)
/-- The next call with its mark; the output (none, if T calls did not suffice); the same as a game of the supply statement. -/
def next (l : List Ans) : Pt × Option Mark := match P.t.go l fun _ => none with | .ask p n _ => (p, n) | _ => ([], none)
def out (l : List Ans) : List Str × Claims := match P.t.go l fun _ => none with | .done o => o | _ => ([], ⟨[], [], [], []⟩)
def Γ : Game W.toValidator := ⟨P.c, P.files, P.r, fun l => (P.next l).1, fun l => (P.out l).1, fun l => (P.out l).2.notes⟩
def put (l : List Ans) : Option Ans := (P.next l).2.bind (·.put)
/-- The tape as G answers: where a mark sets blocks, only block 0 is drawn. All below reads such tapes. -/
def eff : Tape T := fun j => ((List.ofFn ω).foldl (fun l a => l ++ [fun i => if i = 0 then a i else (P.put l).getD a i]) []).getD j (ω j)
def Marks (n : Mark) : Prop := ∃ j < T, (P.next ((List.ofFn ω).take j)).2 = some n
/-- V accepts, and the blocks do not parse or E holds; Y is the word of a key that never logged m. -/
def Lost (E : Claims → Chain → List (Form × Signed) → Prop) : Prop := let o := P.out (.ofFn ω)
  P.Γ.report ω ≠ none ∧ ∀ ch ∈ parse P.c o.1, ∀ tx ∈ txs P.c o.1, o.2.Fits ∧ E o.2 ch tx
def Dev : Prop := P.Lost ω (·.Dev P.c)
def Thf : Prop := P.Lost ω fun N _ tx => N.Thf P.c tx fun Y m => ∃ u, Y = P.Y u ∧ ∀ n, P.Marks ω n → n.u ≠ u ∨ n.m ≠ m
/-- Some call holds a digest that was made under a key never shown. -/
def Shade : Prop := ∃ n j, P.Marks ω n ∧ j < T ∧ (P.Γ.pt ω j).drop 68 = n.shade

/-! ## The finder of the supply statement, on groups (b false) and on approvals (b true), whose columns it compares and never decodes. -/
def Sub (o : Octet) (i : ℕ) (os : List ℕ) : Prop :=
  ∃ s, Path (fun d s => P.Γ.Known ω s ∧ 60 ≤ d.length ∧ d <+: H s) 64 os ((o.pts.getD i []).drop 68) s
/-- No answer at its points was set; an approval is reported, asked in order, and shows its columns and messages. -/
def Good (o : Octet) : Prop := (∀ j < T, P.Γ.pt ω j ∈ o.pts → P.Γ.G ω j (P.Γ.pt ω j) = none → P.put ((List.ofFn ω).take j) = none) ∧
  if b then o ∈ W.apps P.c P.files (P.Γ.G ω T) (P.out (.ofFn ω)).1 ∧
    (∀ i n, P.Γ.G ω (n + 1) (o.pts.getD i []) ≠ none → ∀ p ∈ o.deps.getD i [], P.Γ.G ω n p ≠ none) ∧ P.Sub ω o 1 [64] ∧ P.Sub ω o 2 [64] ∧
    ∀ p ∈ o.places, P.Sub ω o 0 (64 :: (112 + 64 * (p / 16)) :: (down 4 p).map (64 * ·))
  else P.Γ.Good ω o
def rerun (j : Fin T) (k : Fin N) : Tape T := P.eff (if b then fun i => if i < j then ω i else τ k i else P.Γ.rerun ω τ j k)
def want (j : Fin T) : Set ℕ := let x := P.Γ.pt ω j; {p | (if b then p < 2 ^ 10 else p < 2 ^ 16 ∧ Game.clear x (ω j) = ω j) ∧
  P.Γ.G ω j x = none ∧ ∃ o, P.Good ω b o ∧ (o.pts.head? = some x ∧ p ∈ o.places ∨ x ∈ o.pts.tail ∧ p = 0)}
def cover (j : Fin T) (n : ℕ) : Set ℕ := {p | ∃ k : Fin N, k.1 < n ∧ p ∈ P.want (P.rerun ω τ b j k) b j}
def reads (j : Fin T) : ℕ := sInf {n | P.want ω b j ⊆ P.cover ω τ b j n ∨ n = N}
/-- From here on b says: approvals too. -/
def Seen (ω' : Tape T) : Prop := ω' = ω ∨ ∃ a ≤ b, ∃ j k, k.1 < P.reads ω τ a j ∧ ω' = P.rerun ω τ a j k
def Row (a : St) : Prop := ∃ o, ∃ j : Fin T, ∃ g m₂ m₇ C, P.Good ω false o ∧ o.pts.head? = some (P.Γ.pt ω j) ∧ o.Msg (P.Γ.Known ω) g 1 m₂ ∧
  o.Msg (P.Γ.Known ω) g 6 m₇ ∧ let S := P.cover ω τ false j (P.reads ω τ false j)
  (∀ p ∈ S, ∃ ω', P.Seen ω τ false ω' ∧ o.Col (P.Γ.Known ω') g p (C p)) ∧ Rows W.1 {p ∈ S | W.keep P.files o m₂ m₇ p (C p)} C a
/-- Strings of the names, and two strings a press. -/
def Named (s : Str) : Prop := let o := P.out (.ofFn ω)
  (∃ ch ∈ parse P.c o.1, ∃ tx ∈ txs P.c o.1, o.2.Pub P.c ch tx s) ∨ ∃ n, P.Marks ω n ∧ (s = n.c1 ∨ s = n.rt)
def Short : Prop := Pair nmf fun s => P.Named ω s ∨ P.Γ.Known ω s
def Wide : Prop := Pair (·.take 60) fun s => P.Named ω s ∨ (∃ ω', P.Seen ω τ b ω' ∧ P.Γ.Known ω' s) ∨ Spelled 0 (P.Row ω τ) s
end Play

/-! ## The claims. V's coins, keys (z, tn, y), coins by request, answers and tapes are uniform. -/
/-- Any net and files; the program reads V's coins and the keys' words. -/
structure World (W : Warden) (U : ℕ) where
  (c : Cfg) (files : W.Files) (B : Coin → (Fin U → Str) → Pg U) (T N : ℕ)
namespace World
variable {W : Warden} {U : ℕ} (X : World W U) (n : ℕ) (b : Bool)
/-- The mean of f in mode n; in mode 6 the words are y. The first call is idle. -/
def avg (f : Play W U → Tape X.T → (Fin X.N → Tape X.T) → ℝ) : ℝ :=
  mean fun x : (Coin × (Fin U → Wd 32 × Wd 32 × Wd 47) × (Req U → Luck)) × Tape X.T × (Fin X.N → Tape X.T) =>
    let (r, k, σ) := x.1; let Y := fun u => if n < 6 then vk (k u).1 else (k u).2.2.1 ++ [0]
    let P : Play W U := ⟨X.c, X.files, r, Y, .ask [] none fun _ => (X.B r Y).play fun q =>
      press (W.dev X.files) n (W.hm X.files) (k q.u).1 (k q.u).2.1 (Y q.u) (σ q) q⟩; f P (P.eff x.2.1) x.2.2
def pr (E : Play W U → Tape X.T → Prop) : ℝ := X.avg n fun P ω _ => if E P ω then 1 else 0
def thf := X.pr n Play.Thf
def short := X.pr n Play.Short
def wide := X.avg n fun P ω τ => if P.Wide ω τ b then 1 else 0
def reruns := X.avg n fun P ω τ => ∑ a with a ≤ b, ∑ j, (P.reads ω τ a j : ℝ)
def gaps := |X.thf 1 - X.thf 2| + 2 * X.pr 3 Play.Shade + |X.thf 3 - X.thf 4| + |X.thf 5 - X.thf 6| +
  X.pr 6 fun P _ => Slack (W.hm P.files) P.Y
/-- Pairs cost what Level says; a run counts T, which must also exceed 2^14 permutations a press and all strings named. 0.7071 stands for 1/√2. -/
def Priced : Prop := 2 ^ 140 ≤ X.N ∧ X.short n ≤ X.T / 2 ^ 127 ∧ X.wide n b ≤ X.T * (1 + X.reruns n b) / (0.7071 * 2 ^ 240)
end World
variable (W : Warden)
/-- Terms as in Supply. -/
def Spend : Prop := Supply W.1 ∧ (∀ c files r g bs, W.run c files r g bs ≠ none → (W.apps c files g bs).length ≤ 2 ^ 44) ∧
  (∀ U : ℕ, Pr (fun x : Wd 144 × (Fin U → Wd 47) => Slack x.1 fun u => (x.2 u).1 ++ [0]) ≤ U / 2 ^ 119) ∧
  ∀ U (X : World W U), 0 < X.N → let T : ℝ := X.T
    (X.reruns 0 false ≤ T / 4 ∧ X.pr 0 Play.Dev ≤
      T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + T / (4 * X.N) + X.short 0 + X.wide 0 false) ∧
    X.reruns 6 true ≤ 1025 * T ∧ X.thf 0 ≤ X.gaps +
      T / 2 ^ 125 + 64 * (T + U + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + 1025 * T / X.N + X.short 6 + X.wide 6 true
/-- The readings at 120.2 bits, and at 114.2 plus the gaps. -/
def LevelGaps : Prop := ∀ U (X : World W U), (X.T ^ 10 ≤ 2 ^ 1202 → X.Priced 0 false → X.pr 0 Play.Dev ≤ 1 / 2) ∧
  (X.T ^ 10 ≤ 2 ^ 1142 → U ≤ 2 ^ 100 → X.Priced 6 true → X.thf 0 ≤ 1 / 2 + X.gaps)
end
end ByteValidator
