import NextBlock.Code.OwnerAsks
import Planted.ExampleChains
/-! Two chains with a wish inside the guard; the listed strings hold no pair (WishFacts). -/
namespace ByteValidator.PlantedCases
deriving instance DecidableEq for Note
instance (p : Place) (Y : Str) : Decidable (∃ r, p = .key Y r) := match p with
  | .key y r => decidable_of_iff (y = Y) ⟨fun e => ⟨r, e ▸ rfl⟩, fun ⟨_, e⟩ => (Place.key.inj e).1⟩
  | .pad => isFalse nofun
  | .raw _ => isFalse nofun
instance (p : Place) : Decidable (∀ Y r, p = .key Y r → Y.length = 48 ∧ r.length = 64) := match p with
  | .key y r => decidable_of_iff (y.length = 48 ∧ r.length = 64) ⟨fun h _ _ e => (Place.key.inj e).1 ▸ (Place.key.inj e).2 ▸ h, fun h => h _ _ rfl⟩
  | .pad => isTrue nofun
  | .raw _ => isTrue nofun
instance (a : Acct) : Decidable a.Fits := by unfold Acct.Fits; infer_instance
def tried (c : Cfg) (w : Wish) (ch : Chain) : List Str := let e := c.ix w.l
  (List.range ((ch.file c e).length + (ch.file c (e + 1)).length + 2 * w.parts.length + 1)).flatMap fun i => [e, e + 1].flatMap fun f =>
    [dmc c (le 32 (w.salt + i)) f, two 12 0 (H (dmc c (le 32 (w.salt + i)) f)) []]
def A1 : Acct := acct (.key (vk (zero 32)) (zero 64))
def wish (o : Note) (l : Nat) : Wish := ⟨A1, [(o, zero 32)], [], zero 64, [[], []], 1, l, [0], 0, fun _ _ => ⟨zero 32, rfl⟩⟩
def n2 : Note := nt (H A1.akc) ((H ((fm 0 (le 32 1) [] []).alc 0)).take 32) 0 9
/-- A mint; a mint and its spend, which files two names and makes n2. -/
def tA : List Str × Wish := ([b0 (H A1.akc)], wish (nt (H A1.akc) al0 0 10) 1)
def tB : List Str × Wish := ([b0 (H A1.akc), fb (fm 1 (le 32 1) [n2.cm c0, (out (le 32 1) 1 0).cm c0] [(nt (H A1.akc) al0 0 10).nf c0 0, dum 1])], wish n2 2)
def e1 : Lim := ⟨0, 0, 2, 901⟩
def Fct (o : List Str × Wish) (m : Nat) : Prop := ∃ ch ∈ parse c0 o.1, Small c0 ch ∧ ch.len < 2 ^ 25 ∧ ch.txs.length = m ∧ o.2.Guard c0 ch [zero 32] e1 ∧
  Clean (pubs c0 ch (o.2.ins.map (·.1)) ++ tried c0 o.2 ch)
end ByteValidator.PlantedCases
