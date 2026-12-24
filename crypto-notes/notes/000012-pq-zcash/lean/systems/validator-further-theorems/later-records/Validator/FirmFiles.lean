import Validator.Statement
import Validator.ValidatorParts.NodeMoves
open Finset Polynomial Classical
namespace ByteValidator
noncomputable section
variable (W : Warden)
variable (n : Node) (ι : List ByteArray → W.Files) (δ : ℕ)
/-- On these files no verdict reads V's coins. Files that pass are such, but for few coins. -/
def Firm (c : Cfg) (fl : W.Files) : Prop := ∀ r r', W.run c fl r = W.run c fl r'
def Draw : Prop := ∀ c fl, Pr (fun r => (∃ g bs, W.run c fl r g bs ≠ none) ∧ ¬ Firm W c fl) ≤ 1 / 2 ^ 109
/-- On firm files a move passes iff it is allowed and V takes the new chain from the start; for a load, the empty chain will do. -/
def Replay : Prop := ∀ g m o, n.after δ g m ≠ none → (∀ i, let y := ghost (m.take i); Firm W y.c (ι y.fl)) → let y := ghost (m ++ [o])
  ∀ bs, bs = y.bs ∨ bs = [] ∧ (∃ b f p, o.1 = .load b f p) → (n.after δ g (m ++ [o]) ≠ none ↔ (ghost m).May δ o.1 ∧ W.run y.c (ι y.fl) o.2 g bs ≠ none)
/-- The first string counts the blocks, so a node can move net and files itself. Bytes held, with lo the chain at the deepest undo:
names that a form may still meet there, mints unborn, coins untaken there or made since, anchors, a record an era; a record a block. -/
def Kept : Prop := ∀ g m, ∀ s ∈ n.after δ g m, let y := ghost m; let c := y.c; val (s.headD []) = y.bs.length ∧ ∃ ch ∈ parse c y.bs,
  ∃ lo ∈ parse c (y.bs.take (y.top - δ)), let a := fun l : List Form => (l.map (·.n)).sum
  (s.map (·.length + 1)).sum ≤ 40 * a (ch.forms.filter fun x => lo.len + 1 < (c.era x.t + 1) * c.E + c.lag + c.life) +
    96 * (ch.mints.filter (lo.len ≤ ·.t + c.delay)).length + 144 * ((ch.moves.flatMap (·.2.out)).length - (lo.moves.flatMap (·.2.ids)).length) +
    112 * c.life + 300 * min (c.era ch.len + 1) 1024 + a ch.forms / 2 ^ 14 + 2 ^ 12 * (δ + 1)
/-- What a later stage finds, by the first byte of a string (then a count of blocks): exactly the live names and unborn mints; roots, frontier;
records of closed files; ids made less taken, each with its value and owner; the pool. Unclaimed: ripeness, links, counts, the last hash (at a stop not the hash sent). -/
def Hand : Prop := ∀ g m, ∀ s ∈ n.after δ g m, m ≠ [] → let c := (ghost m).c; ∀ ch ∈ parse c (ghost m).bs, let l := ch.len; let k := fun t => le 4 (t + 1)
  let u := fun a o w => ((s.drop 2).filter (·.head? = some a)).map fun e => (e.drop o).take w
  let v := fun a (p : ℕ → Prop) (L : List (ℕ × Str)) => ((u a 1 77).filter fun e => p (val (e.take 4) - 1)).Perm ((L.filter (p ·.1)).map fun z => k z.1 ++ z.2)
  v 0 (fun t => l + 1 < (c.era t + 1) * c.E + c.lag + c.life) (ch.forms.flatMap fun x => (x.filed c).map (x.t, ·)) ∧
  v 1 (l ≤ · + c.delay) (ch.mints.map fun x => (x.t, le 2 x.i ++ le 7 x.v ++ x.ow)) ∧ (l < 2 ^ 25 → ∀ j, (j < c.life → j ≤ l →
    (u 4 45 64)[j]? = tn 23 (ch.leaf c (l - j)) 40 0) ∧ (l.testBit j → (u 6 (133 + 64 * j) 64).head? = tn 23 (ch.leaf c l) (15 + j) (l / 2 ^ j - 1))) ∧
  ((u 5 0 0).length = min (c.era l) 1023 ∧ ∀ e ∈ range (min (c.era l) 1023), let x := (ch.file c e).length / 3 / 2 ^ 19 + 1
    let t := tn 25 (H ∘ ch.flc c e); (u 5 53 (137 + 64 * x)).reverse.getD e [] = le 4 e ++ [1, 19] ++ le 2 x ++ zero 64 ++ t 28 0 ++ (List.range x).flatMap (t 19)) ∧
  ((u 2 5 38).diff (u 3 5 38)).Perm ((ch.moves.flatMap fun z => (z.2.coins z.1).map (·.1)).diff (ch.moves.flatMap (·.2.ids))) ∧
  (∀ e ∈ u 2 5 87, ∃ z ∈ ch.moves, ∃ x ∈ (z.2.coins z.1).zip z.2.out, e.take 46 ++ e.drop 55 = x.1.1 ++ le 8 x.1.2 ++ x.2.drop 20) ∧
  (u 6 5 32).head? = le 32 ({ch with len := l + c.delay}.pool c).toNat
/-- The node as a validator: its files are the moves. The same program, before V on the last net, files and blocks. -/
abbrev Warden.live : Warden := {W with
  Files := Moves, hm m := W.hm (ι (ghost m).fl), keep _ := W.keep (ι [])
  run c m _ g bs := if c = (ghost m).c ∧ bs = (ghost m).bs ∧ m ≠ [] ∧ n.after δ g m ≠ none then some ⟨[], [], []⟩ else none}
def World.again {W : Warden} {n ι δ U} (X : World (W.live n ι δ) U) : World W U := ⟨X.Z.then fun z => .out ⟨z.1, fun Y =>
  (z.2 Y).then fun y => .out (y.1, ⟨ι (ghost y.2.1).fl, y.2.1.2⟩, y.2.2)⟩, X.T, X.N⟩
/-- Rules and dates named at any time, each before its coins: any event D at the node (Broken, Thf, a breach of Always) costs the draws,
beside its chance in each world again. -/
def Late : Prop := ∀ U L T N (Z : Pg 0 (Σ h : Str, (Fin U → Str) → Pg U (Life U (fun m => W.hm (ι (ghost m).fl) = h) L [])))
  (D : Cfg → List Str → Claims → (Fin U → Str) → (Mark → Prop) → Prop),
  let X : (Fin L → Coin) → World (W.live n ι δ) U := fun ρ => ⟨Z.then fun z => .out ⟨z.1, fun Y => (z.2 Y).then fun x =>
    (x.over ρ).then fun (m, o) => .out ((ghost m).c, m, fun _ => .out ((ghost m).bs, o))⟩, T, N⟩
  let E := fun V (P : Play V U) (ω : Tape T) => ∃ o R, P.Ends ω o R ∧ D o.c o.bs o.N P.Y (P.Marks ω)
  (mean fun ρ => (X ρ).pr 0 (E _)) ≤ L / 2 ^ 109 + (mean fun ρ => (X ρ).again.pr 0 (E _)) ∧ ∀ M ρ, Z.Tries M → (X ρ).again.Z.Tries M
def Loaded : Prop := Apart ∧ Few W.1 ∧ Reals W.1 ∧ Always W.1 ∧ Listed W.1 ∧ Calls W ∧ Plain W ∧ Bounds W ∧
  Draw W ∧ ∃ e : List ByteArray = W.Files, ∀ δ, Replay W n (cast e) δ ∧ Kept n δ ∧ Hand n δ ∧ Late W n (cast e) δ
end
end ByteValidator
