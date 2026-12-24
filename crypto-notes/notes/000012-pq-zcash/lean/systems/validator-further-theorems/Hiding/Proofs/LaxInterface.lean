import Validator.ValidatorProofs.DeferredIface
import Hiding.HidingStatement
/-! What is taken from the lax validator; it holds for laxU. As PartsZ, less approvals; the last clause is Stray on witnesses. -/
open Classical
namespace ByteValidator
open _root_.ByteValidator.Core
structure PartsL (V : Validator) where
  L : Leaf0 V
  I : ℕ → Log → Prop
  start : I 0 fun _ => none
  old : ∀ n g, I n g → I (n + 1) g
  new : ∀ n g p, I n g → g p = none → (U Ans).P (fun a => ¬ I (n + 1) (@Function.update _ _ (fun _ _ => propDecidable _) g p (some a))) ≤
    1 / 2 ^ 133 + (4 * n + 3) / 2 ^ 256
  Sound : Cfg → V.Files → Prop
  few : ∀ c fl, Pr (fun r => (∃ g bs, V.run c fl r g bs ≠ none) ∧ ¬ Sound c fl) ≤ 1 / 2 ^ 110
  glue : ∀ c fl r g bs R, V.run c fl r g bs = some R → ∃ ch, ∃ os : List Oc0, (parse c bs = some ch ∧ R.octets = os.map L.pub) ∧
    (∀ o ∈ os, L.Der g o ∧ V.keep fl (L.pub o) = L.keep o.κ o.six) ∧
    (∀ n g0, I n g0 → (∀ p, (g0 p).map (· 0) = (g p).map (· 0)) → (∀ p, ¬ p[0]! < 32 → g0 p = g p) → Sound c fl →
      ∀ S : Str → Prop, (∀ s, Spelled 3 (fun a => ∃ z ∈ R.seals, z.Read V g a) s → S s) → ∀ o ∈ os, ∀ j < o.xs.length, let x := o.xs[j]!; ∃ b : Body,
      (L.pub o).Sp S j b ∧ L.chk o.κ (L.nm x) b.c1 b.rt (b.ms 6) o.six ∧ (∀ p ∈ L.places (o.an 6), L.keep o.κ o.six (b.m 1) (b.m 6) p (b.col p)) ∧ L.Tied S x b.c1) ∧
    ∀ z ∈ ch.txs, ∀ (Kn K1 : Str → Prop) (d : Str), let s := frame 26 0 d; (∀ o ∈ os, ∀ j < o.xs.length, let x := o.xs[j]!
      z.1.core z.2 <+: x.pre → ∃ c1 rt, L.Tied K1 x c1 ∧ L.Has o.κ Kn (L.nm x) c1 rt) → Kn s → K1 (two 12 0 (H s) []) →
      ¬ Pair (·.take 62) Kn → ¬ Pair nmf K1 → ¬ (name (H s) ∈ z.1.nf ++ z.1.as ∨ (H s).take 62 ∈ z.1.cms)
end ByteValidator
