import Vrf.Transparency.Cipher.Statement.More
/-! # No store of proofs: each proof draws a number, sends it and hashes it with the statement -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists
section
variable {S W Z P K N : Type} {V : Z → Type} {rel : S → W → Prop} [Fintype N] [Nonempty N]
/-- From a system for numbered statements. -/
def unnumbered (Γ : System (fun s : S × N => rel s.1) V P K) : System rel V (N × P) Unit :=
  bare rel (fun s w => sample (unif N) >>= fun ν => Option.map (ν, ·) <$> Γ.prove (s, ν) w) fun s π => Γ.verify (s, π.1) π.2
/-- Its simulator counts a guess only at a number that it drew. -/
def Tester.unnumbered (T : Tester (S × N) W P V) : Tester S W (N × P) V where
  σ := T.σ × List (S × N)
  start := (T.start, [])
  simulate s u := sample (unif N) >>= fun ν => (fun r => (r.1.map (ν, ·), r.2, (s, ν) :: u.2)) <$> T.simulate (s, ν) u.1
  guess u z := ((T.guess u.1 z).filter (·.1 ∈ u.2)).map fun x => (x.1.1, x.2)
  set u := T.set u.1
end
/-- The store is not needed, at the chance that two of `n` numbers meet, once in each world. -/
def Numbers : Prop := ∀ (S W Z P K N : Type) (V : Z → Type) [∀ z, Nonempty (V z)] (rel : S → W → Prop) [Fintype N] [Nonempty N]
    (Γ : System (fun s : S × N => rel s.1) V P K) (T : Tester (S × N) W P V) (E₀ : Env Z V),
  (∀ ε, Sound Γ E₀ ε → Sound (unnumbered Γ) E₀ ε) ∧
  (∀ ε, Hides Γ T E₀ true ε → ∀ keep, Hides (unnumbered Γ) T.unnumbered E₀ keep fun q d h n => ε q d h n + n ^ 2 / card N) ∧
  (∀ np nv ns, Lawful Γ T np nv ns → Lawful (unnumbered Γ) T.unnumbered np nv ns) ∧
  ∀ (G : Type) (RG : G → Type) (E : Env _ (Two RG V)) B, (unnumbered Γ).incomplete E B =
    Γ.incomplete E (B >>= fun x => (fun ν => ((x.1, ν), x.2)) <$> sample (unif N))
/-- The same job, for statements with a number that only the hashes read. -/
def Job.numbered {K Key Pub U Y S : Type} {C : Keys K Key Pub U Y} {rel : S → Key × Key → Prop} (j : Job C rel) (N : Type) :
    Job C fun s : S × N => rel s.1 :=
  { j with
    A := ⟨j.A.St × N, (j.A.pub ·.1), (j.A.call ·.1), (j.A.circuit ·.1), (j.A.rows ·.1), (j.A.top ·.1), (j.A.outs ·.1), (j.A.gates ·.1)⟩
    claim t := (j.claim t.1, t.2), turn t := j.turn t.1, iff t := j.iff t.1 }
/-- **Trees from an ideal cipher, with numbers of 128 bits.** The bounds of `CipherTrees` hold with no store, and `n²/2^128` more for
hiding. Numbered jobs have layouts of the same length. -/
def NumberedTrees : Prop := ∀ (F : Whole) (K : Blocks F) (Key Pub U Y S I : Type) [Fintype I] (C : Keys F.G.K Key Pub U Y)
    (e : C.Exact (F.dm + 1)) (rel : S → Key × Key → Prop) (J : I → Job C rel),
  (∀ i (a : Laid K (J i)), ∃ a' : Laid K (Job.numbered (J i) (Bits (Fin 128))), a'.blocks = a.blocks) ∧
  ∀ (a : (i : I) → Laid K (Job.numbered (J i) (Bits (Fin 128)))) (r b : ℕ),
  Covered F → card K.B = 2 ^ 96 → F.G.τ ≤ 11 → F.cap ≤ 128 → b ≤ 512 → (∀ i, (a i).blocks ≤ b ∧ (J i).z.steps.length ≤ r) →
  let A i := (a i).part e
  let Γ := unnumbered (Part.system A); let T := (Part.tester A).unnumbered; let E₀ := Part.env A (cipher F); let k := b * calls F r
  Sound Γ E₀ (fun q d h => card I * (3 * Core.work q d (h + 2 * k) / 2 ^ 128)) ∧
  (∀ keep, Hides Γ T E₀ keep fun q d h n => card I * cipherErr F.faker.stuck (Core.work q d (h + n * k)) n + n ^ 2 / 2 ^ 128) ∧
  Lawful Γ T (b * (calls F r + 2 * F.z.counters)) k k
end Vrf.Transparency.Post
