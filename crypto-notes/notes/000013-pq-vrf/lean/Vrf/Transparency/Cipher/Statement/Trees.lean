import Vrf.Transparency.Cipher.Statement.Shared
import Vrf.Transparency.Cipher.Proof.Above
import Vrf.Transparency.Quantum.Statement.Hashed
/-! # The directory's proofs on trees from an ideal cipher

Each node and leaf of the tree is expanded by the cipher in counter mode. The key is the seed, and a block is the proof's salt
with a counter. All shapes of proof use one cipher. The other hashes take the statement and the salt, each challenge hashes the
whole transcript, and the hash of a label covers the commitments. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists

/-- Salts and counters are written one to one into blocks, and a commitment is two blocks. -/
structure Blocks (F : Whole) : Type 1 where
  (B N : Type) [finB : Fintype B] [neB : Nonempty B] (blk : B × N ↪ F.Seed) (com : F.Com ↪ F.Seed × F.Seed)
attribute [instance] Blocks.finB Blocks.neB
/-- The cipher in both directions. -/
abbrev Cip (F : Whole) := (F.Seed × Unit) × Bool × F.Seed
abbrev cipher (F : Whole) := Core.idealCipher (F.Seed × Unit) F.Seed
section List
variable {F : Whole} (K : Blocks F) {T R J W Wit : Type} [Fintype T] [Fintype W] {z : Size} (L : Lists F.G.K (Empty ⊕ T) R J W z)
variable [Fintype L.St] [Nonempty L.St]
abbrev Whole' := Script (S := (wrap F L).S) L.rel (L.St × K.B)
instance : Finite (Whole' K L) := @Ctr.finite_script (wrap F L).S L.rel _ (inferInstanceAs (Finite L.St)) (inferInstanceAs (Finite Unit))
  (inferInstanceAs (Finite (Fin 2 → F.G.K))) _
instance : Nonempty (Whole' K L) := ⟨((Classical.arbitrary L.St, Classical.arbitrary _, (default, 0, 0), ()), none, fun _ => none, none)⟩
/-- The list proof with a fresh salt that is sent, fresh coins, and hashes that take the statement. -/
@[reducible] def salted : Whole :=
  { F with
    Tail := T, Pad := z.Pad, R := L.rel, ln := 4, co := .fresh, sa := .direct (.refl _), finT := inferInstance, finP := inferInstance
    z := { F.z with Salt := L.St × K.B, Sent := K.B, D := Whole' K L, covers := true, binds := true, finSalt := inferInstance
                    finSent := inferInstance, finD := .ofFinite _, neSalt := inferInstance, neSent := inferInstance, neD := inferInstance } }
/-- A leaf takes `b + 2` blocks. The first two are its commitment, and all are cut into its tape with no loss of uniformity. -/
structure Layout where
  (b : ℕ) (ctr : F.P × Bool ⊕ F.Leaf × Fin (b + 2) ↪ K.N) (cut : (i : Fin F.G.τ) → (Fin (b + 2) → F.Seed) → (salted K L).S.Tape i)
  (even : ∀ i, (unif _).map (cut i) = unif _) (com : ∀ i y, K.com (cut i y).1 = (y 0, y 1))
variable {K L} (Y : Layout K L)
/-- The form that `Vole.SentHides` takes. -/
@[reducible] def Layout.form : Ciphered :=
  { salted K L with
    A := Unit, B := K.B, Ctr := K.N, nb := Y.b + 2, h := 2 * (F.cap + F.G.τ) + (Y.b + 2) * F.G.τ
    blk := K.blk, ctr := Y.ctr, cut := Y.cut, even i := by convert Y.even i, name := .refl _, direct := rfl, script := .refl _
    few c hc := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Ctr.few (salted K L) c hc)) _
    sent := some (Equiv.uniqueProd _ _).symm }
namespace Layout
@[reducible] def points : Fintype Y.form.Pts :=
  haveI := Finite.of_injective _ (K.blk.injective.comp fun a b e => (Prod.mk.inj e).2 : Function.Injective fun n => K.blk (Classical.arbitrary _, n))
  haveI : Finite F.P := .of_injective (fun p => Y.ctr (.inl (p, true))) fun _ _ e => by simpa using e
  @Fintype.ofFinite _ (@Qrom.Normal.Trees.Witness.finite_pt _ _ _ (inferInstanceAs (Finite L.St)) (inferInstanceAs (Finite Unit))
    (inferInstanceAs (Finite (Fin 2 → F.G.K))) this (inferInstanceAs (Finite (Option _))))
abbrev Ans := Two (fun _ : Cip F => F.Seed) Y.form.Ans
def enc (σ : L.St × K.B) (s : F.Seed) (x : F.P × Bool ⊕ F.Leaf × Fin (Y.b + 2)) : Prog _ Y.Ans F.Seed :=
  call (R := Y.Ans) (.inl ((s, ()), true, K.blk (σ.2, Y.ctr x)))
/-- Nodes and leaves are encryptions. Their points stay among the random oracles, and no routine calls them. -/
def grow : (c : Y.form.Pts) → Prog _ Y.Ans c.Ans
  | .node σ p s => do pure (← Y.enc σ s (.inl (p, false)), ← Y.enc σ s (.inl (p, true)))
  | .leaf σ i j s => Y.cut i <$> Vole.all fun n => Y.enc σ s (.inr (⟨i, j⟩, n))
  | c => call (R := Y.Ans) (.inr c)
variable (U : L.Use Wit)
def system : System U.rel Y.Ans (Proof Y.form.ops) Unit := bare U.rel
  (fun s w => (Y.form.ops.prove (s, (blank U).say s w) ((blank U).str s w)).via Y.grow) fun s π => (Y.form.ops.verify s π).via Y.grow
/-- The simulator of hashed trees, run on the cipher, which it never programs. -/
def tester : Tester L.St Wit (Proof Y.form.ops) Y.Ans :=
  let T := Blank.tester (S := Y.form.S) (blank U) (hashedTells Y.form.faker ⟨fun _ _ => none, fun _ _ _ => none⟩) True
  { σ := T.σ, start := T.start, simulate s u := (T.simulate s u).via Y.grow
    guess u := fun | .inl _ => none | .inr c => T.guess u c
    set u b := fun | .inl _ => none | .inr c => T.set u b c }
end Layout
end List

section Directory
variable {F : Whole} (K : Blocks F) {Key Pub U Y S I : Type} {C : Keys F.G.K Key Pub U Y} (e : C.Exact (F.dm + 1))
  {rel : S → Key × Key → Prop}
/-- A job with finitely many statements and at least one, a layout for its leaves, and at least one counter. -/
structure Laid (j : Job C rel) where
  [fin : Fintype ((j.live F).lists C).St] [ne : Nonempty ((j.live F).lists C).St] (Y : Layout K ((j.live F).lists C))
  (counter : Fin F.z.counters)
variable {K}
def Laid.blocks {j : Job C rel} (a : Laid K j) : ℕ := letI := a.fin; letI := a.ne; a.Y.b + 2
def Laid.part {j : Job C rel} (a : Laid K j) : Part rel fun _ : Cip F => F.Seed :=
  letI := a.fin; letI := a.ne
  { St := _, Z := a.Y.form.Pts, P := _, V := a.Y.form.Ans, law := Pt.law, r := _, Γ := a.Y.system (use F e j), T := a.Y.tester (use F e j)
    claim t := j.claim t.1, turn t := j.turn t.1, iff t := j.iff t.1
    fin := a.Y.points, ne := .intro ⟨Classical.arbitrary _, Classical.arbitrary K.B, 0, 0, [], default, (), 0, fun _ => 0, fun _ _ => 0, 0, 0, a.counter⟩ }
end Directory

/-- Hiding at the work `W` for `n` proofs: hidden seeds with two proofs to a salt, lists of commitments, a new tree that meets a
hidden node, giving up, and three proofs with one salt. -/
def cipherErr (stuck W n : ℝ) : ℝ := √(4.001 * W / 2 ^ 128) + 8 * √W / 2 ^ 128 + n / 2 ^ 100 + 2 * n * stuck + n ^ 3 / 2 ^ 194 + 1 / 2 ^ 230
/-- **Trees from an ideal cipher,** with salts of 96 bits, leaves of at most `b ≤ 512` blocks and at most `r` rounds. A routine makes at
most `k` calls to the cipher. Hiding holds if a statement that comes again gets the stored proof. -/
def CipherTrees : Prop := ∀ (F : Whole) (K : Blocks F) (Key Pub U Y S I : Type) [Fintype I] (C : Keys F.G.K Key Pub U Y)
    (e : C.Exact (F.dm + 1)) (rel : S → Key × Key → Prop) (J : I → Job C rel) (a : (i : I) → Laid K (J i)) (r b : ℕ),
  Covered F → card K.B = 2 ^ 96 → F.G.τ ≤ 11 → F.cap ≤ 128 → b ≤ 512 → (∀ i, (a i).blocks ≤ b ∧ (J i).z.steps.length ≤ r) →
  let A i := (a i).part e
  let Γ := Part.system A; let T := Part.tester A; let E₀ := Part.env A (cipher F); let k := b * calls F r
  Sound Γ E₀ (fun q d h => card I * (3 * Core.work q d (h + 2 * k) / 2 ^ 128)) ∧
  Hides Γ T E₀ true (fun q d h n => card I * cipherErr F.faker.stuck (Core.work q d (h + n * k)) n) ∧
  Lawful Γ T (b * (calls F r + 2 * F.z.counters)) k k
end Vrf.Transparency.Post
