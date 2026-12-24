import Homomorphic.Definitions
import Homomorphic.Background.Writing
import Shared.Cryptography.Approximate

/-!
# From tables to bit strings, and from exact rows to fair coins (Remark 7.5)

The scheme is described on its natural types, with rows that are exactly uniform. Here it becomes a `LeveledScheme`: the data are
written as strings, and key generation is replaced by an algorithm with fair coins that is within `2 ^ (-n)` of it.
-/

noncomputable section
namespace Homomorphic
open Complexity Cryptography

/-- The algorithms take polynomial time. The keys are drawn approximately, to any desired precision. -/
structure Scheme.AlmostEfficient {α : Type} (e : α → Tree) {PK SK Ct : α → Type} [∀ a, Coded (PK a)] [∀ a, Coded (SK a)]
    [∀ a, Coded (Ct a)] (E : ∀ a, Scheme (PK a) (SK a) (Ct a)) : Prop where
  gen : PApprox e fun a => (E a).gen
  enc : PSample (ext e fun a => PK a × F2) fun p => (E p.1).enc p.2.1 p.2.2
  eval : PTime (ext e fun a => PK a × Σ m, Program m × (Fin m → Ct a)) fun p => (E p.1).eval p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  dec : PTime (ext e fun a => SK a × Ct a) fun p => (E p.1).dec p.2.1 p.2.2

variable {PK : ℕ × ℕ → Type} {SK Ct : ℕ → Type} [∀ a, Bits (PK a)] [∀ a, Coded (PK a)] [∀ a, Coded (Idx (PK a))]
  [∀ n, Bits (SK n)] [∀ n, Coded (SK n)] [∀ n, Coded (Idx (SK n))] [∀ n, Bits (Ct n)] [∀ n, Coded (Ct n)] [∀ n, Coded (Idx (Ct n))]

/-- `E'` runs the algorithms of `E` on strings of the same sizes, with keys that are within `2 ^ (-n)` of those of `E`. Its errors
are larger by at most `2 ^ (-n)`, and an attacker's advantage by twice that. -/
structure LeveledScheme.Implements (E' : LeveledScheme) (E : ∀ a : ℕ × ℕ, Scheme (PK a) (SK a.1) (Ct a.1)) : Prop where
  publicLength : ∀ n d, E'.publicLength n d = len (PK (n, d))
  secretLength : ∀ n, E'.secretLength n = len (SK n)
  cipherLength : ∀ n, E'.cipherLength n = len (Ct n)
  runs : ∃ (writePK : ∀ n d, PK (n, d) ↪ Str (E'.publicLength n d)) (writeSK : ∀ n, SK n ↪ Str (E'.secretLength n))
    (writeCt : ∀ n, Ct n ↪ Str (E'.cipherLength n)), ∀ n d,
      Close (1 / 2 ^ n) (E'.scheme n d).gen ((E (n, d)).gen.map fun k => (writePK n d k.1, writeSK n k.2)) ∧
      (∀ pk x, (E'.scheme n d).enc (writePK n d pk) x = ((E (n, d)).enc pk x).map (writeCt n)) ∧
      (∀ pk m C c, (E'.scheme n d).eval (writePK n d pk) m C (fun i => writeCt n (c i)) = writeCt n ((E (n, d)).eval pk m C c)) ∧
      ∀ sk c, (E'.scheme n d).dec (writeSK n sk) (writeCt n c) = (E (n, d)).dec sk c
  correct : ∀ {n d ε}, (E (n, d)).Correct ε → (E'.scheme n d).Correct (ε + 1 / 2 ^ n)
  evaluates : ∀ {n d S ε}, (E (n, d)).Evaluates d S ε → (E'.scheme n d).Evaluates d S (ε + 1 / 2 ^ n)
  hides : ∀ {n d S ε}, (E (n, d)).Hides S ε → (E'.scheme n d).Hides S (1 / 2 ^ n + ε + 1 / 2 ^ n)

theorem Scheme.AlmostEfficient.exists_implements {E : ∀ a : ℕ × ℕ, Scheme (PK a) (SK a.1) (Ct a.1)}
    (time : AlmostEfficient Coded.enc E)
    (same : ∀ n d, (E (n, d)).dec = (E (n, 0)).dec) (hPK : Legible Coded.enc PK) (hSK : Legible Coded.enc SK)
    (hCt : Legible Coded.enc Ct) : ∃ E' : LeveledScheme, E'.Implements E := by
  obtain ⟨writePK, readPK, _, _, projPK, rightPK⟩ := hPK.exists_strings
  obtain ⟨writeSK, readSK, wSK, rSK, -, rightSK⟩ := hSK.exists_strings
  obtain ⟨writeCt, readCt, wCt, rCt, projCt, rightCt⟩ := hCt.exists_strings
  replace wSK := ((efficient_iff (f := writeSK)).2 wSK).call.{0}
  replace rSK := ((efficient_iff (f := readSK)).2 rSK).call.{0}
  replace wCt := ((efficient_iff (f := writeCt)).2 wCt).call.{0}
  replace rCt := ((efficient_iff (f := readCt)).2 rCt).call.{0}
  obtain ⟨gen, _, close⟩ := time.gen.exists_sample (k := fun a => a.1) (by ptime)
  obtain ⟨-, _, eval, dec⟩ := time
  let scheme (n d : ℕ) : Scheme (Str (len (PK (n, d)))) (Str (len (SK n))) (Str (len (Ct n))) :=
    { gen := (gen (n, d)).map fun k => (writePK _ k.1, writeSK n k.2)
      enc := fun pk x => ((E (n, d)).enc (readPK _ pk) x).map (writeCt n)
      eval := fun pk m C c => writeCt n ((E (n, d)).eval (readPK _ pk) m C fun i => readCt n (c i))
      dec := fun sk c => (E (n, 0)).dec (readSK n sk) (readCt n c) }
  have rounding (n d) {φ : PK (n, d) × SK n → ℝ} {ε : ℝ} (le : (E (n, d)).gen.ex φ ≤ ε) (h0 : ∀ k, 0 ≤ φ k) (h1 : ∀ k, φ k ≤ 1) :
      (gen (n, d)).ex φ ≤ ε + 1 / 2 ^ n := by linarith [(abs_le.1 ((close (n, d)).abs_ex_sub_le h0 h1)).2]
  refine ⟨⟨_, _, _, scheme, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only [scheme, Prod.eta]; efficient
  · dsimp only [scheme, Prod.eta]; efficient
  · refine efficient_iff.2 (wCt (by ptime) (eval.pull
      (fun p : Σ a : ℕ × ℕ, Str (len (PK a)) × Σ m, Program m × (Fin m → Str (len (Ct a.1))) =>
        ⟨p.1, readPK _ p.2.1, p.2.2.1, p.2.2.2.1, fun i => readCt _ (p.2.2.2.2 i)⟩) (.ext_mk ?_ ?_)))
    · exact ptree_ext
    · dsimp only; ptime
  · refine efficient_iff.2 (dec.pull (fun p : Σ n, Str (len (SK n)) × Str (len (Ct n)) => ⟨(p.1, 0), readSK _ p.2.1, readCt _ p.2.2⟩)
      (PTree.ext_mk (show PTime _ fun p : Σ n, Str (len (SK n)) × Str (len (Ct n)) => (p.1, 0) by ptime) ?_))
    dsimp only; ptime
  · refine ⟨fun n d => ⟨writePK (n, d), Function.LeftInverse.injective (rightPK _)⟩,
      fun n => ⟨writeSK n, Function.LeftInverse.injective (rightSK _)⟩, fun n => ⟨writeCt n, Function.LeftInverse.injective (rightCt _)⟩,
      fun n d => ⟨(close (n, d)).map _, fun _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_⟩⟩ <;>
    simp only [scheme, Function.Embedding.coeFn_mk, rightPK, rightSK, rightCt, same n d]
  · intro n d ε correct x
    simpa only [scheme, Encryption.error, Law.ex_map, Law.pr_map, rightPK, rightSK, rightCt, same n d] using
      rounding n d (correct x) (fun _ => Law.pr_nonneg _ _) fun _ => Law.pr_le_one _ _
  · intro n d S ε correct m C depth size x
    simpa only [scheme, Law.ex_map, Law.pi_map, Law.pr_map, rightPK, rightSK, rightCt, same n d] using
      rounding n d (correct m C depth size x) (fun _ => Law.pr_nonneg _ _) fun _ => Law.pr_le_one _ _
  · intro n d S ε hides x x'
    have near (x : F2) : Close (1 / 2 ^ n) ((scheme n d).view fun _ => x)
        (((E (n, d)).view fun _ => x).map fun v => (writePK _ v.1, writeCt n v.2)) := by
      simp only [scheme, Encryption.view, Law.map_bind, Law.bind_map, Law.map_map, rightPK]
      exact (close (n, d)).bind_left _
    exact ((near x).indist.trans ((hides x x').map_proj
      (((projPK _).comp IsProj.id.fst).prodMk ((projCt n).comp IsProj.id.snd)))).trans (near x').symm.indist

end Homomorphic
