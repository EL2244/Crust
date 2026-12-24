import Validator.Spec
/-! Explicit chains. A: a mint of 10, then a note of 100. B: spent twice. C: spent from an account. D: fee over cap. -/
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
      dmc c (zero 32) (c.ix x.l), two 12 0 (H (dmc c (zero 32) (c.ix x.l))) []]) ++ (ch.moves.flatMap (·.2.calls) ++
  cl.flatMap fun o => let k := o.kx c ++ c.pid; let w := wd (o.cm c) 0; [o.nkc c, o.pkc c, o.owc c, o.call c] ++
    (List.range 1024).flatMap fun f => let y := two 10 f k w; [y, two 12 0 (H y) []]))))
def apubs (a : Acct) : List Str := (List.range 16).flatMap fun p => (List.range 4).flatMap fun d =>
  a.akc :: a.po :: subc 2 (d + 1) (a.node d (2 * p)) (a.node d (2 * p + 1)) :: (a.pl p).calls p
def npubs (N : Claims) : List Str := pubs c ch N.notes ++ ((N.signed ++ ch.txs.map (·.2)).flatMap (·.calls) ++ (N.plans.flatMap (·.calls) ++ N.accts.flatMap apubs))
end
/-- The explicit premise: the listed strings have different digests on 255 bits. -/
def Clean (l : List Str) : Prop := (l.eraseDups.map fun s => val (nmf (H s))).Nodup
instance (l) : Decidable (Clean l) := by unfold Clean; infer_instance
def c0 : Cfg := {pid := zero 31, E := 16, lag := 2, life := 8, delay := 0, b0 := ⟨0, zero 32, 2, 10⟩, brs := []}
def blkOf (l : List Str) : Str := zero 196 ++ l.flatMap (fun x => le 1 x.length ++ x) ++ zero (12 - l.length)
def al0 : Str := (H (Mint.alc ⟨0, 0, [], 0⟩)).take 32
def nt (ak a : Str) (j v : Nat) : Note := ⟨ak, zero 32, zero 32, a, j, v⟩
def b0 (ak : Str) : Str := blkOf [[0, 1] ++ H ((nt ak [] 0 0).owc c0) ++ zero 12 ++ le 7 10]
def fm (t : Nat) (a : Str) (cms nf : List Str) : Form := ⟨t, 1, 2, 1, 1 + 2 ^ 15, 2, 0, 0, 0, [0, 0], [a], cms, nf⟩
def fb (x : Form) : Str := blkOf [[0, 0], le 9 x.w ++ [0, 0], x.as.flatten, x.cms.flatten, x.nf.flatten]
def out (a : Str) (j v : Nat) : Note := nt (zero 64) ((H ((fm 0 a [] []).alc 0)).take 32) j v
def dum (t : Nat) : Str := name (H (dmc c0 (le 32 t) 0))
def sp1 (ak a : Str) (t : Nat) : Str := fb (fm t a [(out a 0 9).cm c0, (out a 1 0).cm c0] [(nt ak al0 0 10).nf c0 0, dum t])
def acct (x : Place) : Acct := ⟨1, zero 64, zero 32, fun p => if p = 0 then x else .pad⟩
def qD : Plan := ⟨zero 44, zero 64, zero 64, zero 64, zero 64, zero 64, 2, 0, 10, 0, 1⟩
def oA : List Str × Claims := ([b0 (zero 64), fb (fm 1 (le 32 1) [(out (le 32 1) 0 100).cm c0, (out (le 32 1) 1 0).cm c0] [dum 1, dum 2])], ⟨[out (le 32 1) 0 100], [], [], []⟩)
def oB : List Str × Claims := ([b0 (zero 64), sp1 (zero 64) (le 32 1) 1, sp1 (zero 64) (le 32 2) 2], ⟨[nt (zero 64) al0 0 10], [], [], []⟩)
def oC (x : Place) : List Str × Claims := let ak := H (acct x).akc; ([b0 ak, sp1 ak (le 32 1) 1], ⟨[nt ak al0 0 10], [], [], [acct x]⟩)
def oD : List Str × Claims := ([b0 (zero 64), sp1 (zero 64) (name (H qD.B)) 1], ⟨[], [], [qD], []⟩)
instance (o : Note) : Decidable o.Fits := by unfold Note.Fits; infer_instance
/-- The chain parses, is small and backed, pays fees from the pool, has distinct leaves; no pair is listed; E holds. -/
def Fact (o : List Str × Claims) (E : Chain → Prop) : Prop := ∃ ch ∈ parse c0 o.1, Small c0 ch ∧ ch.purse = some 0 ∧ 0 ≤ ch.pool c0 ∧ ch.pool c0 ≤ 10 ∧
  (ch.mints.map (·.cm c0) ++ ch.forms.flatMap (·.cms)).Nodup ∧ (∀ n ∈ o.2.notes, n.Fits) ∧ Clean (npubs c0 ch o.2) ∧ E ch
instance (o E) [DecidablePred E] : Decidable (Fact o E) := by unfold Fact; exact Option.decidableExistsMem _
def EA (ch : Chain) : Prop := (ch.forms.flatMap (·.nf)).Nodup ∧ 1 < ch.len ∧ (out (le 32 1) 0 100).cm c0 ∈ ch.born c0 1 ∧ (out (le 32 1) 0 100).nf c0 0 ∉ ch.file c0 0
def EB (ch : Chain) : Prop := ∃ k k' : Fin ch.forms.length, k ≠ k' ∧ 0 < ch.forms[k].n ∧ 0 < ch.forms[k'].n ∧
  ch.forms[k].nf[0]? = (nt (zero 64) al0 0 10).nf c0 0 ∧ ch.forms[k'].nf[0]? = (nt (zero 64) al0 0 10).nf c0 0
def EC (x : Place) (ch : Chain) : Prop := ∃ z ∈ ch.txs, 0 < z.1.n ∧ z.1.nf[0]? = (nt (H (acct x).akc) al0 0 10).nf c0 0
def ED (ch : Chain) : Prop := ∃ z ∈ ch.txs, z.1.as[0]? = name (H qD.B) ∧ z.1.fee = 1
instance : DecidablePred EA := fun _ => by unfold EA; infer_instance
instance : DecidablePred EB := fun _ => by unfold EB; infer_instance
instance (x) : DecidablePred (EC x) := fun _ => by unfold EC; infer_instance
instance : DecidablePred ED := fun _ => by unfold ED; infer_instance
/-- A wallet that fits. -/
def w0 : Wallet := ⟨vk (zero 32), zero 64, zero 64, zero 32, zero 32, zero 32, le 32 1, zero 64, zero 64, 10, 0, 1, 1, 1⟩
instance (c) (w : Wallet) : Decidable (w.Fits c) := by unfold Wallet.Fits; infer_instance
end ByteValidator.PlantedCases
