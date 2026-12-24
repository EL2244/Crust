import Validator.Spec
/-! Two explicit chains. A: a mint of 10, then a form that makes a note of 100. B: a mint of 10, spent twice. -/
namespace ByteValidator.PlantedCases
def nodes (t : Nat) : Nat → Nat → Str → Str → Str → List Str
  | 0, _, _, _, _ => []
  | n + 1, d, x, y, z => let a := two t (d + 1) x y; let b := two t (d + 1) z z; let w := H b; a :: b :: nodes t n (d + 1) (H a) w w
section
variable (c : Cfg) (ch : Chain) (cl : List Note)
def Small : Prop := (∀ x ∈ ch.forms, c.era x.t = 0 ∧ x.l ≤ 1) ∧ (ch.born c 0).length ≤ 2 ∧ (ch.file c 0).length ≤ 5
instance : Decidable (Small c ch) := by unfold Small; infer_instance
def pubs : List Str := ch.forms.flatMap (fun x => nodes 23 40 0 (ch.leaf c x.l 0) (ch.leaf c x.l 1) (zero 64)) ++
  ([0, 1].flatMap (fun f => [ch.flc c f 0, ch.flc c f 1, ch.flc c f 2] ++ nodes 25 19 0 (H (ch.flc c f 0)) (H (ch.flc c f 1)) (H (ch.flc c f 2))) ++
  (ch.mints.flatMap (fun m => [m.alc, m.call c]) ++
  (ch.forms.flatMap (fun x => (List.range (x.n / 2 + 1)).flatMap fun g => [x.Ac, x.alc g, cmc c [] ((H (x.alc g)).take 32) 1 0,
      dmc c (zero 32) (c.ix x.l), two 12 0 (H (dmc c (zero 32) (c.ix x.l))) []]) ++
  cl.flatMap fun o => let k := o.kx c ++ c.pid; let w := wd (o.cm c) 0; [o.nkc c, o.pkc c, o.owc c, o.call c] ++
    (List.range 1024).flatMap fun f => let y := two 10 f k w; [y, two 12 0 (H y) []])))
end
/-- The explicit premise: the listed strings have different digests on 255 bits. -/
def Clean (l : List Str) : Prop := (l.eraseDups.map fun s => val (nmf (H s))).Nodup
instance (l) : Decidable (Clean l) := by unfold Clean; infer_instance
deriving instance DecidableEq for Mint, Form, Chain
def c0 : Cfg := {pid := zero 31, E := 16, lag := 2, life := 8, delay := 0, bd := zero 32, rs := 2, sub := 10}
def blk (l : List Str) : Str := zero 196 ++ l.flatMap (fun x => le 1 x.length ++ x) ++ zero (12 - l.length)
def nt (a : Str) (j v : Nat) : Note := ⟨zero 64, zero 32, zero 32, a, j, v⟩
def m0 : Mint := ⟨0, 0, H ((nt [] 0 0).owc c0), 10⟩
def o0 : Note := nt ((H m0.alc).take 32) 0 10
def b0 : Str := blk [[0, 1] ++ m0.ow ++ zero 12 ++ le 7 10]
/-- A form on anchor 1, fee 1, two actions. -/
def fm (t : Nat) (cms nf : List Str) : Form := ⟨t, 1, 2, 1, 1 + 2 ^ 15, 2, 0, 0, 0, [0, 0], [le 32 t], cms, nf⟩
def fb (x : Form) : Str := blk [[0, 0], le 9 x.w ++ [0, 0], x.as.flatten, x.cms.flatten, x.nf.flatten]
def out (t j v : Nat) : Note := nt ((H ((fm t [] []).alc 0)).take 32) j v
def dum (t : Nat) : Str := name (H (dmc c0 (le 32 t) 0))
def xA : Form := fm 1 [(out 1 0 100).cm c0, (out 1 1 0).cm c0] [dum 1, dum 2]
def xB (t : Nat) : Form := fm t [(out t 0 9).cm c0, (out t 1 0).cm c0] [o0.nf c0 0, dum t]
def bsA := [b0, fb xA]
def bsB := [b0, fb (xB 1), fb (xB 2)]
def chA : Chain := ⟨2, [m0], [xA]⟩
def chB : Chain := ⟨3, [m0], [xB 1, xB 2]⟩
/-- The ledger's tests. -/
def Pool (c : Cfg) (ch : Chain) : Prop := 0 ≤ ch.pool c ∧ ∀ x ∈ ch.forms, 0 < x.fee ∧ x.vbal = 0 ∧ x.l ≤ x.t ∧ x.t < x.l + c.life
def Leaves (c : Cfg) (ch : Chain) : Prop := (ch.mints.map (·.cm c) ++ ch.forms.flatMap (·.cms)).Nodup
def Names (ch : Chain) : Prop := (ch.forms.flatMap (·.nf)).Nodup
instance (c ch) : Decidable (Pool c ch) := by unfold Pool; infer_instance
instance (c ch) : Decidable (Leaves c ch) := by unfold Leaves; infer_instance
instance (ch) : Decidable (Names ch) := by unfold Names; infer_instance
/-- The clause Backed on one list. -/
def Cov (c : Cfg) (bs : List Str) (ch : Chain) : Prop := ∃ u ∈ purse c bs,
  u + ch.pool c + (((ch.mints.filter (ch.len ≤ ·.t + c.delay)).map (·.v)).sum : Nat) ≤ c.sub * bs.length
/-- Closed facts that need values of H: proved in Facts. -/
def FactA : Prop := parse c0 bsA = some chA ∧ purse c0 bsA = some 0 ∧ Leaves c0 chA ∧ Names chA ∧ (out 1 0 100).nf c0 0 ∉ chA.file c0 0 ∧
  Clean (pubs c0 chA [out 1 0 100])
def FactB : Prop := parse c0 bsB = some chB ∧ purse c0 bsB = some 0 ∧ Leaves c0 chB ∧ Clean (pubs c0 chB [o0])
theorem small : (Small c0 chA ∧ Pool c0 chA ∧ chA.pool c0 = 9) ∧ Small c0 chB ∧ Pool c0 chB ∧ chB.pool c0 = 8 := by decide +kernel
end ByteValidator.PlantedCases
