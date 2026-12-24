import Validator.Statement
import NextBlock.Code.OwnerAsks
/-! On any net that V takes, who holds t keys can make the next block. The header of the main statement holds; the host must not search.
The program picks net, files, chain, wish and keys, and may have asked any point before. With Bounds (names are filed under t approvals,
the pool covers live notes) this holds on t fresh presses, alone in the NEXT block. The chance of a pair is not bounded.
In c, K, price and stop bound what moves; a late record may raise the price to dear, and so make notes dust.
A V that refuses all files meets the claim. Routes of clear coins may be shut. Nodes and late rules are reached through Replay, by hand.
The host, not the prototype's, makes one seal and its fillers in 2^47 calls. It masks from fr (program time; no pair as advice), yet is not release
in mode 0 (other retries): Hides does not reach it. It sets no expiry and real inputs first; the prototype's wallet shuffles them.
A device's tests are not modelled: the prototype's needs k ≠ 0, its own aux, its wallet's outputs and floor; it sends stub and wire,
while the host reads the full reply. Near K's end a payment can make notes that are past K at birth; no rule of V can bar that.
Outside: old or foreign replies, other forms, odd n, n past lim, clear parts, dust, eras past K,
heights from 2^25 or the stop (a record may set it near), races, miners, whole calls, time. -/
open Classical
namespace ByteValidator
/-- The chain, the part of the log on which V takes it, the wish if any, the keys (z, tn) of the seats. -/
structure Tip where
  (bs : List Str) (g : List (Pt × Ans)) (w : Ask) (k : List (Wd 32 × Wd 32))
/-- If the program ends within T calls in a chain that V takes and a wish inside the guard, V takes the block that host and devices make,
but for: nonces that all fail, the test of files, a pair (255 bits) of listed strings. -/
def Thaws (W : Warden) (Y : Host W) : Prop := ∀ (Z : Pg 0 (Cfg × W.Files × (Coin → Pg 0 Tip))) (L : Luck) (T : ℕ), let S := T + 2 ^ 47
  let t := fun r => Z.play (·.u.elim0) fun (c, fl, B) => (B r).play (·.u.elim0) fun o => .done (c, fl, o)
  let P := fun r => Play.mk (V := W.1) r (nofun : Fin 0 → Str) ((t r).bind fun (c, fl, o) =>
    (Y.pay c fl (o.g.lookup ·) o.bs o.w).bind fun x => (x.2.zip o.k).foldr
      (fun (q, z, tn) e l => press (W.dev (W.hm fl)) 0 (W.hm fl) z tn (vk z) L q fun y => e (l ++ [y]))
      (fun l => (Y.close x.1 l).bind fun b => .done ⟨c, fl, o.bs ++ [b], ⟨[], [], [], [], []⟩⟩) [])
  let p := fun E : _ → _ → _ → _ → _ → _ → Prop => Pr fun ((r, ω) : Coin × Tape S) => ∃ c fl o,
    ((t r).go ((List.ofFn ω).take T) fun _ => none) = Q.done (c, fl, o) ∧ ∃ ch ∈ parse c o.bs, E r ω c fl o ch
  p (fun r ω c fl o ch => (∀ y ∈ o.g, (P r).G ω S y.1 = y.2) ∧ W.run c fl r (o.g.lookup ·) o.bs ≠ none ∧
    Asks c ch (o.k.map (·.1)) (Y.lim c fl (c.br ch.len)) o.w ∧
    ¬ ∃ o' R, (P r).Ends ω o' R ∧ ∃ ch' ∈ parse c o'.bs, Done c ch ch' o.w) ≤ (S + 1) / 2 ^ 200 + 1 / 2 ^ 113 +
  p fun r ω c _ o ch => ∃ w ∈ o.w.getLeft?, Pair nmf fun s => ch.Pub c (w.ins.map (·.1)) s ∨ (∃ n, (P r).Marks ω n ∧ s = n.c1) ∨ w.Tried c ch s
/-- Any born note above the floor has a wish: all of it, less the fee, to any word. -/
def Sweeps : Prop := ∀ c (ch : Chain) (a : Acct) (o : Note) (z : List (ℕ × Str)) own e, a.Fits → 0 < a.t → z.length = a.t → (z.map (·.1)).Nodup →
  (∀ s ∈ z, s.1 < 16 ∧ ∃ r, a.pl s.1 = .key (vk s.2) r) → o.Fits → o.ak = H a.akc → (∃ u < ch.len, o.cm c ∈ ch.born c u) → List.length own = 64 → c.Sane →
  let v := (c.br ch.len).price * (851 + 470 * a.t); v ≤ o.v → c.Open (c.br ch.len) ch.len → ∃ w : Wish, (w.a, w.ins, w.outs, w.own) = (a, [(o, a.bl)], [], own) ∧
    w.fee = v ∧ ((∀ f < 1024, o.nf c f ∉ ch.file c f) → o.v ≤ ch.pool c → w.Guard c ch (z.map (·.2)) e)
end ByteValidator
