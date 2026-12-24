import VrfRefine.LatticeVrf.Witness
/-! # Pins: the games are those of Vrf.Core, and they are played with the crate's calls -/
noncomputable section
namespace VrfRefine.LatticeVrf.Witness
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice Vrf.Core
open Common (Bytes unif)

/-- Wide holds on one of the two kinds of machine. -/
theorem wide_iff : Wide ↔ System.Platform.numBits = 64 := by
  unfold Wide
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]
/-- With one code c at all tables, each game has the value that Vrf.Core gives to the scheme of c. -/
theorem games_read {S : Scheme Bytes Answers} (c : Code S) (U : S.Users) :
    let C := fun _ : Oracle => c; let E := rom cat1; let T := c.scheme; let M := T.system U
    (T.keygen = c.keygen ∧ T.eval = c.eval ∧ T.prove = c.prove ∧ T.verify = c.verify) ∧
    ((∀ t A, wrong C t A = T.wrong E t A) ∧ (∀ A, forks C A = T.forks E A) ∧ (∀ A, collides C A = T.collides E A) ∧
      (∀ t A, hits C t A = T.hits E t A) ∧ (∀ w A, displays C w A = T.displays E w A) ∧
      ∀ m N χ w (A : S.Owner m N), steers C χ w A = T.steers E χ w A) ∧
    (∀ x a, gapAt C x a = T.gapAt E x a) ∧ (∀ due A, gaps C U due A = M.chance E (Scheme.gaps (S := T) U due) A) ∧
    (∀ A, errs C U A = M.chance E (Scheme.errs (S := T) U) A) ∧ (∀ A, lies C U A = M.chance E (Scheme.lies (S := T) U) A) ∧
    (∀ A, mauls C U A = M.chance E (Scheme.mauls (S := T) U) A) ∧ (∀ A, real C U A = M.real E A) ∧
    (∀ μ A, pseudorandom C U μ A = M.pseudorandom E μ A) ∧ ∀ n A, predicts C U n A = M.chance E (M.predicts n) A :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨fun _ _ => mean_of fun _ => rfl, fun _ => mean_of fun _ => rfl, fun _ => mean_of fun _ => rfl,
    fun _ _ => mean_of fun _ => rfl, fun _ _ => mean_of fun _ => rfl, fun _ _ _ _ _ => mean_of fun _ => rfl⟩,
    fun _ _ => mean_of fun _ => rfl, fun _ _ => mean_of fun _ => rfl, fun _ => mean_of fun _ => rfl, fun _ => mean_of fun _ => rfl,
    fun _ => mean_of fun _ => rfl, fun _ => mean_of fun _ => rfl, fun _ _ => mean_of₂ fun _ => rfl, fun _ _ => mean_of fun _ => rfl⟩
/-- A claim of either form holds of `code`, at outside calls that read the table. -/
theorem claims_read (claim) (hw : Wide) : let C rule g := code rule (ideal g) (eager (ideal g)) g
    (Judged claim → ∀ rule, claim rule (C rule)) ∧ (Played claim → ∃ rule, claim rule (C rule)) :=
  ⟨fun h rule => h hw rule _ _ met, fun h => let ⟨rule, hr, hp⟩ := Main.proves; ⟨rule, h hw rule _ _ hr hp met⟩⟩

theorem onBytes_slice {α : Type} (s : Slice U8) (k : Slice U8 → Result α) : onBytes (bytes s.val) k = k s := by
  obtain ⟨t, e, hk⟩ := onBytes_fits (α := α) (bytes s.val) (by simp)
  rw [hk, show t = s from Slice.ext _ _ (bytes_injective e)]
theorem result_ok {α : Type} (a d : α) : result (ok a) d = a := result_of ((WP.spec_ok _).2 rfl)
section
variable (rule : Rule) (X : Ext) (D : Cache) (g : Oracle)
/-! The next five hold for all outside calls, also for those that do not compute the table g. -/
/-- The public key is the one that the crate gives for a uniform seed. -/
theorem keygen_reads (pk : Seed → Bytes) (h : ∀ seed : Seed, publicKey (arr _ seed) = ok (pk seed)) :
    Common.fixed g ((fun k => (k.1, k.2.seed)) <$> (code rule X D g).keygen) = (unif Seed).map fun seed => (pk seed, seed) := by
  rw [fixed_map, show Common.fixed g (code rule X D g).keygen = _ from fixed_bind g _ _, PMF.bind_bind]
  refine (congrArg _ (funext fun seed => ?_)).trans (show (Common.fixed g (Common.sample (unif Seed))).bind _ = _ from PMF.bind_bind .. |>.trans
    (congrArg _ (funext fun _ => PMF.pure_bind ..)))
  rw [fixed_map, run_expandSeed, PMF.pure_bind, PMF.pure_bind, h seed, result_ok]; rfl
/-- The output is the crate's. -/
theorem eval_reads (seed pk k) (hk : Common.fixed g (expandSeed cat1 seed) = .pure k) (x y) (h : evaluates (arr _ seed) x = ok y) :
    (code rule X D g).eval pk k (input x) = pure (some y) := by
  obtain rfl := pure_inj ((run_expandSeed g seed).symm.trans hk)
  refine (if_pos (made_iff.2 rfl)).trans (congrArg pure ?_)
  rw [show (input x).1 = bytes x.val from rfl, onBytes_slice, show (keyOf g seed).seed = seed from rfl, h, map_ok, result_ok]
/-- The proof is the crate's. -/
theorem prove_reads (seed pk k) (hk : Common.fixed g (expandSeed cat1 seed) = .pure k) (x) (rnd : Seed) (π)
    (h : proves (arr _ seed) x (arr _ rnd) = ok π) :
    Common.fixed g ((·.1.1) <$> (code rule X D g).prove pk k (input x) rnd) = .pure π := by
  obtain rfl := pure_inj ((run_expandSeed g seed).symm.trans hk)
  rw [fixed_map, show Common.fixed g ((code rule X D g).prove _ _ _ _) = _ from fixed_map g _ _, run_prove, PMF.pure_bind, PMF.pure_bind,
    if_pos (made_iff.2 rfl), show (input x).1 = bytes x.val from rfl, onBytes_slice, show (keyOf g seed).seed = seed from rfl, h, result_ok]
/-- The verdict is the crate's. -/
theorem verify_reads (pk x π : Slice U8) (o) (h : verifies pk x π = ok o) :
    (code rule X D g).verify (bytes pk.val) (input x) (bytes π.val) = pure o := by
  show pure (result _ none) = _
  rw [onBytes_slice, show (input x).1 = bytes x.val from rfl, onBytes_slice, onBytes_slice, h, result_ok]
/-- The game on chosen seeds is won just if the crate accepts another output than it evaluates. -/
theorem lied_iff (seed) (pk x π : Slice U8) (o y) (h1 : publicKey (arr _ seed) = ok (bytes pk.val)) (h2 : verifies pk x π = ok o)
    (h3 : evaluates (arr _ seed) x = ok y) : lied X D (seed, input x, bytes π.val) ↔ ∃ y', o = some y' ∧ y' ≠ y := by
  simp only [lied, h1, bind_tc_ok, show (input x).1 = bytes x.val from rfl, onBytes_slice, h2, h3, map_ok, result_ok]
  cases o <;> simp
end
end VrfRefine.LatticeVrf.Witness
