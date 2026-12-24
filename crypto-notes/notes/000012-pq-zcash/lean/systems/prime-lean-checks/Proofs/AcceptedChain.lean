import Proofs.HistoryInterface
import LedgerSpec.Consensus
/-! What an accepted chain gives. -/
namespace PrimeDesign
variable (c : Cfg) (Hi : Hist) (E : Env) (C : Ev → Prop)
structure Accepted (v : View Hi) (B : List Blk) : Prop where
  run : Run c Hi E C B v.st
  len : B.length = v.ch.len ∧ v.ch.len ≤ 2 ^ 32
  ht : v.ch.all.Pairwise (·.1 ≤ ·.1) ∧ ∀ b ∈ v.ch.all, b.1 < v.ch.len
  filed : ∀ t x, Filed B t x ↔ ∃ b ∈ v.ch.bodies, b.1 = t ∧ x ∈ b.2.words
  window : v.ch.bodies.Pairwise (fun b b' => c.ep b'.1 ≤ c.ep b.1 + 1 → ∀ w ∈ b.2.words, w ∉ b'.2.words) ∧ ∀ b ∈ v.ch.bodies, b.2.words.Nodup
  txok : ∀ b ∈ v.ch.all, ∃ (t : Tx) (id : W), t.body = b.2 ∧ Ok E C t.ok id
  ids : (v.ch.all.flatMap fun b => b.2.eff.ins.map (·.id)).Nodup
  cov : ∀ b ∈ v.ch.bodies, ∃ a Y s e ws w, (a, Y) ∈ v.owed ∧ Run c Hi E C (B.take b.1) s ∧ (e, a) ∈ Hi.seen s ∧ c.ep b.1 ≤ e + 1 ∧
    Ok E C (name c .wd ws) Y ∧ w ∈ ws ∧ Ok E C (b.2.word c e) w
  dated : ∀ b ∈ v.ch.all, c.ep b.1 ≤ c.emax ∧ (b.2.eff.exp = 0 ∨ b.1 ≤ b.2.eff.exp)
def NodeOK : Prop := ∀ (E : Env) (C : Ev → Prop) acc bs v, Ok E C (validate c Hi acc bs) v → ∃ B, Accepted c Hi E C v B
end PrimeDesign
