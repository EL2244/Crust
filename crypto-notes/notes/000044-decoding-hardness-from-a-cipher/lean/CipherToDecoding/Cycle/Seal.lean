import CipherToDecoding.Programs.Rules
import CipherToDecoding.Reduction.Steps

/-!
# A table encrypted under the seed

The text `c` of Step 2 in Proposition 11.1. The table is encrypted under a key of the cipher, and this key is added to
the pad that the seed unlocks.
-/

noncomputable section
namespace CipherToDecoding.Seed
open Complexity Cryptography Filter

variable {E : Secure} {Name F : ℕ → Type} [∀ s, Fintype (F s)] {W : ℕ → ℕ} {ξ : ℝ}
  (seed : Seed ξ fun s => ZMod (E.cipher s).n) (T : TableEncryption E Name F W)

/-- The text of the seed, the padded key, and the encrypted table. -/
abbrev Sealed (s : ℕ) : Type := (seed.Text s × Block (E.cipher s).n) × T.Text s

/-- A seed, and a text that holds the table. -/
def sealed (s : ℕ) (table : Name s → F s → F2) : Law (Str (seed.length s) × seed.Sealed T s) :=
  (T.enc s table).bind fun z => (seed.joint s).map fun p => (p.1, (p.2.1, z.1 + p.2.2), z.2)

/-- Read the pad, remove it from the key, and decrypt. -/
def opened (s : ℕ) (name : Name s) (y : Str (seed.length s) × seed.Sealed T s) : F s → F2 :=
  T.dec s name (y.2.1.2 + seed.read s (y.1, y.2.1.1), y.2.2)

/-- A small program decrypts each vector of the table from the seed. -/
theorem program_opened : ∃ cost width, Small cost ∧ Feasible width ∧
    ∀ᶠ s in atTop, ∀ name, HasProgram (seed.opened T s name) (cost s) (width s) := by
  obtain ⟨c, m, _, _, dec⟩ := T.program
  obtain ⟨c', m', _, _, read⟩ := seed.program
  refine ⟨fun s => (c s + 1) * (c' s + 1), fun s => (m s + 1) * (m' s + 1), by small, by feasible, ?_⟩
  filter_upwards [dec, read] with s dec read name
  have input := IsAffine.id (α := Str (seed.length s) × seed.Sealed T s)
  have both := IsAffine.id (α := Block (E.cipher s).n × Str (seed.length s) × seed.Sealed T s)
  have := ((dec name).comp_affine ((both.snd.snd.fst.snd.add both.fst).prodMk both.snd.snd.snd)).subst
    (read.comp_affine (input.fst.prodMk input.snd.fst.fst))
  exact this

/-- The table is decrypted correctly whenever the pad is read correctly. -/
theorem opened_sealed : ∀ᶠ s in atTop, ∀ table : Name s → F s → F2, (∀ name, hammingNorm (table name) ≤ W s) →
    1 / 2 ≤ (seed.sealed T s table).pr fun y => ∀ name, seed.opened T s name y = table name := by
  filter_upwards [seed.correct] with s correct table sparse
  rw [sealed, Law.pr_bind]
  refine Law.const_le_ex_support _ fun z hz => correct.trans ?_
  rw [Law.pr_map]
  refine Law.pr_mono _ fun p read name => ?_
  simp only [opened, read, LinearBits.add_add_cancel_right]
  exact T.correct s table z hz name (sparse name)

/-- Without the seed, the pad hides the key, and then the cipher hides the table. -/
theorem sealed_hides (table : ∀ s, Name s → F s → F2) :
    (fun s => (seed.sealed T s (table s)).map Prod.snd) ≋ fun s => (seed.sealed T s 0).map Prod.snd := by
  let ideal (s) := (((seed.joint s).map Prod.snd).map Prod.fst).prod (unif (Block (E.cipher s).n))
  have padded (table : ∀ s, Name s → F s → F2) : (fun s => (seed.sealed T s (table s)).map Prod.snd) ≋
      fun s => (ideal s).bind fun p => ((T.enc s (table s)).map Prod.snd).map fun text => (p, text) := by
    refine (Alike.bind (fun s => T.enc s (table s))
      (f := fun s z => ((seed.joint s).map Prod.snd).map fun p => ((p.1, z.1 + p.2), z.2))
      (g := fun s z => (ideal s).map fun p => ((p.1, z.1 + p.2), z.2)) fun z _ => seed.hidden.alike.map
        ((Easy.id.fst.prodMk ((Easy.const fun s => (z s).1).add Easy.id.snd)).prodMk (.const fun s => (z s).2))).congr
      (fun _ => by simp only [sealed, Law.bind_map, Law.map_map]) fun s => Law.ext' fun φ => ?_
    simp only [Law.ex_bind, Law.ex_map]
    refine (Law.ex_comm _ _ _).trans <| Law.ex_congr _ fun z => ?_
    simp only [ideal, Law.ex_prod]
    exact Law.ex_congr _ fun text => (ex_unif_comp (law_add_left z.1) fun u => φ ((text, u), z.2)).symm
  exact (padded table).trans (.trans (.bind ideal fun p _ => (T.hides table).map ((Easy.const p).prodMk .id))
    (padded fun _ => 0).symm)

end CipherToDecoding.Seed
