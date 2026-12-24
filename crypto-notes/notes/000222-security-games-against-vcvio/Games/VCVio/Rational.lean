import Games.Rational.Forge
import Games.VCVio.Dice
/-! The games over finite rational coins in VCVio's terms. -/
open OracleComp OracleSpec Sylvanite References.Oracle
namespace Games.Rational
variable {X Y M PK SK S : Type} (F : Scheme X Y M PK SK S) (k₀ : PK × SK) (s₀ : S)

/-- The scheme as a signature scheme of VCVio. Where a coin stops an algorithm, it returns `k₀`, `s₀` or `false`. -/
def Scheme.alg : SignatureAlg (OracleComp (unifSpec + hs fun _ : X => Y)) M PK SK S where
  keygen := VCVio.ofDice (toDice (fun _ => id) k₀ F.keygen)
  sign pk sk m := VCVio.ofDice (toDice (fun _ => id) s₀ (F.sign pk sk m))
  verify pk m s := VCVio.ofDice (toDice (fun _ => id) false (F.verify pk m s))

theorem alg_eq : VCVio.scheme VCVio.fair (F.alg k₀ s₀) = F.layer k₀ s₀ := by
  simp only [VCVio.scheme, Scheme.alg, Scheme.layer, ← VCVio.dice_toDice, VCVio.toDice_ofDice]
theorem alg_same : (VCVio.scheme VCVio.fair (F.alg k₀ s₀)).Same (F.layer k₀ s₀) :=
  alg_eq F k₀ s₀ ▸ ⟨.refl _, fun _ _ _ => .refl _, fun _ _ _ => .refl _⟩

variable [DecidableEq X] [Fintype Y] [Nonempty Y] [∀ t : (hs fun _ : X => Y).Domain, SampleableType ((hs fun _ : X => Y).Range t)]
  (u : List Y) (hn : u.Nodup) (ha : ∀ y, y ∈ u)
include hn ha

/-- VCVio's random oracle, from the empty table. -/
noncomputable abbrev romRuntime (X Y : Type) [DecidableEq X] [∀ t : (hs fun _ : X => Y).Domain, SampleableType ((hs fun _ : X => Y).Range t)] :=
  VCVio.stateful (hs fun _ : X => Y).randomOracle ∅

theorem euf_ofVCVio (hF : F.Total) (A : (F.alg k₀ s₀).unforgeableAdv) : A.advantage (romRuntime X Y) =
    .ofReal (chance u (F.forge (fresh false) fun pk => ofDice untag (VCVio.forger (A.main pk))) : ℚ) :=
  (VCVio.euf_rom (alg_same F k₀ s₀) A).trans (forge_uniform F k₀ s₀ u hn ha hF false _).symm

theorem euf_toVCVio (o₀ : M × S) (A : Forger X Y M PK S) : ENNReal.ofReal (chance u (F.forge (fresh false) A) : ℚ) ≤
    (⟨fun pk => VCVio.ofForger (toDice tag o₀ (A pk))⟩ : (F.alg k₀ s₀).unforgeableAdv).advantage (romRuntime X Y) := by
  have hu := List.ne_nil_of_mem (ha (Classical.arbitrary Y))
  have := forge_toDice F k₀ s₀ (fresh false) u hu o₀ A
  rw [entry_eq u hu hn ha] at this
  rw [VCVio.euf_rom (alg_same F k₀ s₀)]
  simp only [VCVio.forger_ofForger]
  exact this

theorem nma_ofVCVio (hF : F.Total) (A : (F.alg k₀ s₀).eufNmaAdv) : A.advantage (romRuntime X Y) =
    .ofReal (chance u (F.nma fun pk => ofDice (fun _ => some) (VCVio.toDice (A.main pk))) : ℚ) := by
  have hu := List.ne_nil_of_mem (ha (Classical.arbitrary Y))
  rw [nma_ofDice F k₀ s₀ u hu hF, entry_eq u hu hn ha]
  exact VCVio.nma_rom (alg_same F k₀ s₀) A

theorem nma_toVCVio (o₀ : M × S) (A : PK → Prog X Y (M × S)) : ENNReal.ofReal (chance u (F.nma A) : ℚ) ≤
    (⟨fun pk => VCVio.ofDice (toDice (fun _ => id) o₀ (A pk))⟩ : (F.alg k₀ s₀).eufNmaAdv).advantage (romRuntime X Y) := by
  have hu := List.ne_nil_of_mem (ha (Classical.arbitrary Y))
  have := nma_toDice F k₀ s₀ u hu o₀ A
  rw [entry_eq u hu hn ha] at this
  rw [VCVio.nma_rom (alg_same F k₀ s₀)]
  simp only [VCVio.toDice_ofDice]
  exact this

theorem suf_ofVCVio (hF : F.Total) (A : (F.alg k₀ s₀).strongUnforgeableAdv) : A.advantage (romRuntime X Y) =
    .ofReal (chance u (F.forge (fresh true) fun pk => ofDice untag (VCVio.forger (A.main pk))) : ℚ) :=
  (VCVio.suf_rom (alg_same F k₀ s₀) A).trans (forge_uniform F k₀ s₀ u hn ha hF true _).symm

theorem suf_toVCVio (o₀ : M × S) (A : Forger X Y M PK S) : ENNReal.ofReal (chance u (F.forge (fresh true) A) : ℚ) ≤
    (⟨fun pk => VCVio.ofForger (toDice tag o₀ (A pk))⟩ : (F.alg k₀ s₀).strongUnforgeableAdv).advantage (romRuntime X Y) := by
  have hu := List.ne_nil_of_mem (ha (Classical.arbitrary Y))
  have := forge_toDice F k₀ s₀ (fresh true) u hu o₀ A
  rw [entry_eq u hu hn ha] at this
  rw [VCVio.suf_rom (alg_same F k₀ s₀)]
  simp only [VCVio.forger_ofForger]
  exact this

end Games.Rational
