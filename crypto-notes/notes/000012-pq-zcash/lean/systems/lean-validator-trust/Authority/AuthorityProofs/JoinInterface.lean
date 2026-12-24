import Validator.ValidatorProofs.DeferredIface
import Authority.AuthorityProofs.ApprovalRounds
import Authority.AuthorityProofs.ApprovalInterface
import Authority.AuthorityProofs.ApprovalEquations
import Authority.AuthorityProofs.Loose
/-! What the join takes from its parts; Bounds is proved from these. -/
open Classical
namespace ByteValidator
open _root_.ByteValidator.Core
/-- An approval with the input κ of its type aty (hm at byte 76), the calls of aty, which the report adds to the deps of each round. -/
structure Ap0 extends Apx where
  (aty κ : Str) (D : List Pt)
def Ap0.pub (a : Ap0) : Octet := {a.toApx.pub with deps := a.rs.map (·.deps ++ a.D)}
def Ap0.Der (a : Ap0) (g : Log) : Prop := CallFormat.Wf a.aty a.x ∧ apx g a.aty a.x = some a.toApx ∧ dig g 1 (role "ty a") a.κ = some (a.aty, a.D)
/-- ONE invariant I for all sound files; ONE leaf for all types; ONE approval for each hm (achk is False if the table of hm fails its test).
g0 is the log before blocks were set. -/
structure PartsZ (W : Warden) where
  L : Leaf0 W.1
  pc : Str → Str → Str
  achk : Str → Str → Str → Str → Str → Prop
  akeep : Str → Str → Str → Str → ℕ → Str → Prop
  aknow : ∀ (hm rt : Str) (f : ℕ → Str), Core.Safe (8 * mA) (fun _ _ => True) (fun (ms : List Str) as => let co := acoin 0 as[0]! ++ acoin 1 as[1]!
    achk hm co rt ms[0]! ms[1]! → mA < (U Ans).P (fun a => ∀ p ∈ apPlaces (acoin 2 a), akeep hm co ms[0]! ms[1]! p (f p)) →
    ∃ k z : Str, k.length = 32 ∧ z.length = 32 ∧ sl rt 0 112 = lk hm k (vk z)) 2 [] []
  pl : ∀ s, (apPlaces s).length = 37 ∧ ∀ p ∈ apPlaces s, p < 2 ^ 10
  I : ℕ → Log → Prop
  start : I 0 fun _ => none
  old : ∀ n g, I n g → I (n + 1) g
  new : ∀ n g p, I n g → g p = none → (U Ans).P (fun a => ¬ I (n + 1) (@Function.update _ _ (fun _ _ => propDecidable _) g p (some a))) ≤
    1 / 2 ^ 133 + (4 * n + 3) / 2 ^ 256
  Sound : Cfg → W.Files → Prop
  few : ∀ c fl, Pr (fun r => (∃ g bs, W.run c fl r g bs ≠ none) ∧ ¬ Sound c fl) ≤ 1 / 2 ^ 110
  glue : ∀ c fl r g bs R, W.run c fl r g bs = some R → ∃ ch, ∃ os : List Oc0, (parse c bs = some ch ∧ R.octets = os.map L.pub) ∧
    (∀ o ∈ os, L.Der g o ∧ W.keep fl (L.pub o) = L.keep o.κ o.six) ∧ (∀ o ∈ R.apps, ∃ a : Ap0, a.Der g ∧ o = a.pub) ∧
    (∀ n g0, I n g0 → (∀ p, (g0 p).map (· 0) = (g p).map (· 0)) → (∀ p, ¬ p[0]! < 32 → g0 p = g p) → Sound c fl →
      ∀ S : Str → Prop, (∀ s, Spelled 3 (fun a => ∃ z ∈ R.seals, z.Read W.1 g a) s → S s) → ∀ o ∈ os, ∀ j < o.xs.length, let x := o.xs[j]!; ∃ b : Body,
      ((L.pub o).Sp S j b ∧ L.chk o.κ (L.nm x) b.c1 b.rt (b.ms 6) o.six ∧ (∀ p ∈ L.places (o.an 6), L.keep o.κ o.six (b.m 1) (b.m 6) p (b.col p)) ∧
        L.Tied S x b.c1) ∧ (x.g < x.R → ∃ a : Ap0, (a.x = x ∧ a.Der g ∧ a.pub ∈ R.apps ∧ sl a.κ 76 144 = W.hm fl) ∧ ∃ d : ABody,
          let pl := ((apPlaces (a.ac.drop 1232)).getD · 0); d.Sp S x.as pl ∧ achk (W.hm fl) (a.ac.take 1232) d.rt d.m2 d.m3 ∧
          (∀ q < 37, akeep (W.hm fl) (a.ac.take 1232) d.m2 d.m3 (pl q) (d.col q)) ∧ sl d.rt 0 112 = pc b.c1 b.rt)) ∧
    ∀ (N : Claims) (Kn K1 : Str → Prop) (App : Str → Str → Prop), N.Fits → (∀ o ∈ os, ∀ j < o.xs.length, let x := o.xs[j]!; ∃ c1 rt,
      L.Tied K1 x c1 ∧ L.Has o.κ Kn (L.nm x) c1 rt ∧ (x.g < x.R → App x.m (pc c1 rt))) → (∀ s, N.Pub c ch s → Kn s ∧ K1 s) →
      ¬ Pair (·.take 62) Kn → ¬ Pair nmf K1 → ¬ (ch.Sup c N.notes ∨ ch.Dbl c N.notes ∨ N.Dev c ch) ∧
      ∀ C, N.Thf c ch C → ∃ m k Y, C Y m ∧ k.length = 32 ∧ App m (lk (W.hm fl) k Y)
/-- The hops that are proved, and the link. -/
def Hop01 (W : Warden) : Prop := ∀ U (X : World W U), X.thf 0 ≤ X.thf 1 + 40 * (X.T + U + 1) ^ 2 / 2 ^ 256
def Hop23 (W : Warden) : Prop := ∀ U (X : World W U), X.thf 2 ≤ X.thf 3 + 2 * X.pr 3 Play.Shade + 40 * X.T ^ 2 / 2 ^ 256
def Hop45 (W : Warden) : Prop := ∀ U (X : World W U), X.thf 4 = X.thf 5
def Link (W : Warden) : Prop := ∀ U (X : World W U) M, X.Z.Tries M →
  X.pr 6 (fun P ω => ∃ o R, P.Ends ω o R ∧ Loose vk (W.hm o.files) P.Y) ≤ M * U / 2 ^ 119 + X.T / 2 ^ 256
end ByteValidator
