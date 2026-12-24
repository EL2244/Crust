import Validator.Statement
import NextBlock.Code.OwnerAsks
/-! Under the limits that lim gives, who holds t keys can make the next block. The header of the statement holds; the host must not search.
The program picks net, files, chain, wish and keys, and may have asked any point before. With Bounds (names are filed under t approvals,
the pool covers live notes) this holds on t fresh presses, alone in the NEXT block. The chance of a pair is not bounded.
V runs no lim, and takes rules that halt it; a V that takes fewer chains meets the claim more easily.
The host, not the prototype's, makes one seal and its fillers in 2^47 calls. It masks from fr (program time; no pair as advice), yet is not release
in mode 0: Hides does not reach it. It sets no expiry and real inputs first; the prototype's wallet shuffles them.
A device's tests are not modelled: the prototype's needs k ≠ 0, its own aux, its wallet's outputs and floor; it sends stub and wire,
while the host reads the full reply. Near K's end a payment can make notes that are past K at birth.
Outside: old or foreign replies, other forms, odd n, n past lim, clear parts, dust, eras past K,
heights from 2^25, room to 1,024 (mints halt it), races, miners, whole calls, time. -/
open Classical
namespace ByteValidator
/-- The chain, the part of the log on which V takes it, the wish if any, the keys (z, tn) of the seats. -/
structure Tip where
  (bs : List Str) (g : List (Pt × Ans)) (w : Option Wish) (k : List (Wd 32 × Wd 32))
/-- If the program ends within T calls in a chain that V takes and a wish inside the guard, V takes the block that host and devices make,
but for: nonces that all fail, the test of files, a pair (255 bits) of listed strings. -/
def Thaws (W : Warden) (Y : Host W) : Prop := ∀ (Z : Pg 0 (Cfg × W.Files × (Coin → Pg 0 Tip))) (L : Luck) (T : ℕ), let S := T + 2 ^ 47
  let t := fun r => Z.play (·.u.elim0) fun (c, fl, B) => (B r).play (·.u.elim0) fun o => .done (c, fl, o)
  let P := fun r => Play.mk (V := W.1) r (nofun : Fin 0 → Str) ((t r).bind fun (c, fl, o) =>
    (Y.pay c fl (o.g.lookup ·) o.bs o.w).bind fun x => (x.2.zip o.k).foldr
      (fun (q, z, tn) e l => press (W.dev (W.hm fl)) 0 (W.hm fl) z tn (vk z) L q fun y => e (l ++ [y]))
      (fun l => (Y.close x.1 l).bind fun b => .done ⟨c, fl, o.bs ++ [b], ⟨[], [], [], []⟩⟩) [])
  let p := fun E : _ → _ → _ → _ → _ → _ → Prop => Pr fun ((r, ω) : Coin × Tape S) => ∃ c fl o,
    ((t r).go ((List.ofFn ω).take T) fun _ => none) = Q.done (c, fl, o) ∧ ∃ ch ∈ parse c o.bs, E r ω c fl o ch
  p (fun r ω c fl o ch => (∀ y ∈ o.g, (P r).G ω S y.1 = y.2) ∧ W.run c fl r (o.g.lookup ·) o.bs ≠ none ∧
    (∃ e ∈ Y.lim c fl r (c.br ch.len), ch.len < 2 ^ 25 ∧ ∀ w ∈ o.w, w.Guard c ch (o.k.map (·.1)) e) ∧
    ¬ ∃ o' R, (P r).Ends ω o' R ∧ ∃ ch' ∈ parse c o'.bs, ∀ w ∈ o.w, w.Paid c ch ch') ≤ (S + 1) / 2 ^ 200 + 1 / 2 ^ 113 +
  p fun r ω c _ o ch => ∃ w ∈ o.w, Pair nmf fun s => ch.Pub c (w.ins.map (·.1)) s ∨ (∃ n, (P r).Marks ω n ∧ s = n.c1) ∨ w.Tried c ch s
end ByteValidator
