import Authority.GapGames
import Hiding.Proofs.ReleaseInduction
/-! The two pseudorandomness terms of Hides as advantages in the games of Authority/GapGames. A request may depend on the replies to earlier
ones, so the leaves are replaced one request at a time: the distance of modes 1 and 2 is a sum over requests. Shade moves no call, so Shadow needs no such steps. -/
open Classical
namespace ByteValidator
noncomputable section
/-- The digest that Shadow names for a release, at each nonce: H behind κ on the first group's string, beside the other groups' digests, up the three levels. -/
def hTop (κ : Wd 32) (m : Str × List Str) (no : Fin (2 ^ 29)) : Wd 60 :=
  ⟨(H (frame 31 (7 * 2 ^ 40 + 7 * 2 ^ 32 + no) ((sheaf 0 0 (c1z κ m.1 :: m.2) 2 0).take 128))).take 60, by simp [H_count]⟩
/-- The result of a tree on raw cells, answered as in eff'. -/
def Q.res {α : Type} : Q α → Log → List Ans → Option α
  | .done a, _, _ => some a
  | .ask .., _, [] => none
  | .ask p n k, g, a :: l => let y := (g p).getD (mix (n.bind fun m => if cZ p m a then m.put else none) a); (k y).res (fun x => if x = p then some y else g x) l
/-- One program after another; a program up to its request number j, which ends in the rest. -/
def Hg.andThen {Fl α β : Type} (f : α → Hg Fl β) : Hg Fl α → Hg Fl β
  | out o => f o
  | ask p k => ask p fun a => (k a).andThen f
  | plant d k => plant d (k.andThen f)
  | prove c fl J k => prove c fl J fun y => (k y).andThen f
  | approve fl q z pc k => approve fl q z pc fun y => (k y).andThen f
def Hg.cut {Fl α : Type} : Hg Fl α → ℕ → Hg Fl (Hg Fl α)
  | ask p k, j => ask p fun a => (k a).cut j
  | plant d k, j => plant d (k.cut j)
  | prove c fl J k, j + 1 => prove c fl J fun y => (k y).cut j
  | approve fl q z pc k, j + 1 => approve fl q z pc fun y => (k y).cut j
  | out o, _ => out (out o)
  | prove c fl J k, 0 => out (prove c fl J k)
  | approve fl q z pc k, 0 => out (approve fl q z pc k)
variable {W : Warden} (B : Prover W.Files)
namespace Scene
variable (X : Scene W)
/-- All coins of the game: V's, coins by request, G's answers. -/
abbrev Coins := Coin × (Fin X.R → Lot × Luck) × Tape X.T
variable (n : ℕ) (x : X.Coins)
/-- The program of mean as one; the tree up to request j in mode n; request j as the answers make it. -/
def whole : Hg W.Files (Out B.V) := .ask [] fun _ => X.Z.andThen fun y => (y.2.2 x.1).andThen fun o => .out ⟨y.1, y.2.1, o.1, by constructor <;> exact []⟩
def upto (σ : Fin X.R → Lot × Luck) (j : ℕ) : Q (Hg W.Files (Out B.V)) := ((X.whole B x).cut j).play B n ((List.ofFn σ)[·]?) (fun t _ => .done t) 0
def req (j : ℕ) := (X.upto B n x x.2.1 j).res (fun _ => none) (.ofFn x.2.2)
/-- E holds in the play of t. -/
def sees (E : Play B.V 0 → Tape X.T → Prop) (t : Q (Out B.V)) : Prop := let P : Play B.V 0 := ⟨x.1, nofun, t⟩; E P (P.eff' x.2.2)
/-- The program's bit if requests below j run in mode 2 and the others in mode 1. -/
def mixed (σ : Fin X.R → Lot × Luck) (j : ℕ) : Prop :=
  X.sees B x Play.Says ((X.upto B 2 x σ j).bind fun t => t.play B 1 ((List.ofFn σ)[·]?) (fun o _ => .done o) j)
/-- The leaves of one request: of a release, by group and place; of an approval. What follows the salt in each. -/
abbrev Leaf := Fin 8 × Fin 65536 ⊕ Fin 1024
def leafMsg (j : Fin X.R) (x : X.Coins) (i : Leaf) : Str := (frame 28 0 (zero 32 ++ match X.req B 2 x j, i with
  | some (.prove c fl J _), .inl (g, p) => J[g]?.elim [] fun y => (B.core c fl y ((x.2.1 j).1.sy g)).1 p
  | some (.approve fl q z _ _), .inr p => ((W.dev (W.hm fl)).core z q.k (x.2.1 j).2.sy).1 p
  | _, _ => [])).drop 32
/-- The bit, with request j in mode 2 on the leaves y. -/
def onLeaves (j : Fin X.R) (x : X.Coins) (y : Leaf → Wd 64) : Prop :=
  X.mixed B x (Function.update x.2.1 j ({(x.2.1 j).1 with leaf := fun g p => y (.inl (g, p))}, {(x.2.1 j).2 with leaf := fun p => y (.inr p)})) (j + 1)
/-- What follows key' at request j in mode n: in an approval, in a release. Neither reads key'. -/
def shadeMsg (j : Fin X.R) : Str := match X.req B n x j with
  | some (.approve fl q z pc _) => let a := apOf n W (W.hm fl) q z pc (x.2.1 j).2; (c1Of a.1 (rtOf a.2.1 a.2.2.x) (zero 32)).drop 32
  | _ => []
def topMsg (j : Fin X.R) : Str × List Str := match X.req B n x j with
  | some (.prove c fl J _) => let G := GOf B n c fl J (x.2.1 j).1; (G[0]?.elim [] (·.2.1), (wOf G).tail)
  | _ => ([], [])
/-- Some call p of the play in mode n, on the coins x alone, has f p in S. -/
def hits (f : Pt → Str) (S : Str → Prop) : Prop :=
  X.sees B x (fun P ω => ∃ i < X.T, S (f (P.pt ω i))) ((X.whole B x).play B n ((List.ofFn x.2.1)[·]?) (fun o _ => .done o) 0)
def onShades (y : Fin X.R → Wd 60) : Prop := X.hits B n x (·.drop 68) fun s => ∃ j, s = y j
def onTops (y : Fin X.R → Fin (2 ^ 29) → Wd 60) : Prop := X.hits B n x (fun p => (p.drop 64).take 60) fun s => ∃ j no, s = y j no
end Scene
/-- The distance of modes 1 and 2 is at most a sum of R advantages against H behind fresh salts, on 2^19 + 2^10 leaves each. In any mode, Shadow is
at most the chances that one of T calls holds one of R digests under fresh keys, or of R 2^29; on uniform words these are at most R T/2^480 and 2^29 R T/2^480. -/
def HideGames : Prop := ∀ X : Scene W, let p := X.pr B
  (p 1 Play.Says - p 2 Play.Says = ∑ j, (Keyed h64 (X.leafMsg B j) (X.onLeaves B j) - Blank (X.onLeaves B j)) ∧
    |p 1 Play.Says - p 2 Play.Says| ≤ ∑ j, Prf h64 (X.leafMsg B j) (X.onLeaves B j)) ∧
  ∀ n, p n Play.Shadow ≤ Keyed h60 (X.shadeMsg B n) (X.onShades B n) + Keyed hTop (X.topMsg B n) (X.onTops B n) ∧
    p n Play.Shadow ≤ Prf h60 (X.shadeMsg B n) (X.onShades B n) + Prf hTop (X.topMsg B n) (X.onTops B n) + (2 ^ 29 + 1) * X.R * X.T / 2 ^ 480
end
end ByteValidator
