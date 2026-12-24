import Shared.Cryptography.Ideal.Simulation
import WhiteBox.Cipher.Time
import WhiteBox.Definitions.IdealModel

/-!
# The ideal compiler

Anyone may give the oracle a key, and gets back a random *handle*. Whoever has the handle can run the cipher with that key,
in both directions. This gives an adversary no more than the oracles of Theorem 7.1: it can make up the handles itself, and
run the cipher under its own keys with `L + 1` queries. The imitation fails only if a query concerns the secret key, and
such a query is as good as a correct guess.
-/

-- The instances for tuples of keys, handles and blocks are larger than Lean allows by default.
set_option synthInstance.maxSize 1000

noncomputable section
namespace WhiteBox.Ideal
open Complexity Cryptography Function

/-- There are twice as many handles as keys, so that some are to spare. -/
abbrev Handle (p : Params) : Type := Str (p.keyLength + 1)

/-- The handle of the key `k` is the image of `(k, 0)`. -/
abbrev Naming (p : Params) : Type := Key p × F2 ≃ Handle p

/-- The random choices behind the oracle, at one security parameter. -/
abbrev World (p : Params) : Type := Permutations p × Naming p

variable {p : Params}

instance : Nonempty (Naming p) := Finite.card_eq.1 <| by
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod, Params.keyLength]
  ring

/-- The cipher `E_k`, as a permutation. -/
def cipher (P : Permutations p) (k : Key p) : Equiv.Perm (Block p) :=
  .ofBijective _ (encrypt_bijective (fun ℓ => (P ℓ).injective) k)

theorem cipher_apply (P : Permutations p) (k : Key p) (v : Block p) : cipher P k v = encrypt (P ·) k v := rfl

/-- A query asks for one bit of the handle of a key, or for one bit of the result of running a round permutation or a program
in either direction. -/
abbrev CompilerQuery (p : Params) : Type :=
  Key p × Fin (p.keyLength + 1) ⊕ (Fin (p.L + 1) ⊕ Handle p) × (Bool × Block p) × Fin p.n

/-- The oracle. -/
def World.answer (w : World p) : CompilerQuery p → F2
  | .inl (k, i) => w.2 (k, 0) i
  | .inr (.inl ℓ, q, i) => bothWays (w.1 ℓ) q i
  | .inr (.inr h, q, i) => bothWays (cipher w.1 (w.2.symm h).1) q i

/-- The public string is the handle of the key. -/
def World.compiler (w : World p) : Generator p where
  r₀ := 0
  r₁ := 0
  length := p.keyLength + 1
  key ρ := ρ.2.1
  pub ρ := w.2 (ρ.2.1, 0)
  round _ ℓ := w.1 ℓ
  inverse _ ℓ := (w.1 ℓ).symm
  program h := cipher w.1 (w.2.symm h).1
  inverse_round _ ℓ := (w.1 ℓ).symm_apply_apply

/-- Whoever has a handle can also decrypt. -/
def World.decrypt (w : World p) (x : Handle p × Block p) : Block p := (cipher w.1 (w.2.symm x.1).1).symm x.2

theorem World.decrypt_program (w : World p) (h : Handle p) (v : Block p) : w.decrypt (h, w.compiler.program h v) = v :=
  (cipher w.1 (w.2.symm h).1).symm_apply_apply v

theorem World.isCompiler (w : World p) : w.compiler.IsCompiler :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun (ρ₀ : Str 0) _ _ => (List.ofFn_zero (f := ρ₀)).symm ▸ List.nil_prefix⟩

theorem World.error_eq_zero (w : World p) : w.compiler.error = 0 :=
  Law.pr_eq_zero _ fun (ρ, v) wrong => wrong (by simp only [compiler, Equiv.symm_apply_apply, cipher_apply])

/-! ## Running time -/

section
variable {p : ℕ → Params} (hp : PParams enc p) {ω : ∀ t, World (p t)} {π : Power}
  (ask : Time (ext enc fun t => CompilerQuery (p t)) (fun x => (ω x.1).answer x.2) π)
include hp ask

/-- Every part of the compiler reads its output from the oracle, bit by bit. -/
theorem pgenerator_compiler : PGenerator enc (fun t => (ω t).compiler) π := by
  have rounds (forward : Bool) : Time (ext enc fun t => Handle (p t) × Fin ((p t).L + 1) × Block (p t))
    (fun x i => (ω x.1).answer (.inr (.inl x.2.2.1, (forward, x.2.2.2), i))) π := by relative
  have pub : Time (ext enc fun t => Str 0 × Key (p t) × Str 0)
    (fun x i => (ω x.1).answer (.inl (x.2.2.1, i))) π := by relative
  have program : Time (ext enc fun t => Handle (p t) × Block (p t))
    (fun x i => (ω x.1).answer (.inr (.inr x.2.1, (true, x.2.2), i))) π := by relative
  exact ⟨hp, .const 0, .const 0, hp.keyLength.succ, .of_ptime PTree.self.snd.snd.fst, pub, rounds true, rounds false,
    program⟩

/-- So does the inverse of the program. -/
theorem time_decrypt : Time (ext enc fun t => Handle (p t) × Block (p t)) (fun x => (ω x.1).decrypt x.2) π := by
  have backward : Time (ext enc fun t => Handle (p t) × Block (p t))
    (fun x i => (ω x.1).answer (.inr (.inr x.2.1, (false, x.2.2), i))) π := by relative
  exact backward

end

/-! ## Imitating the compiler -/

/-- The cipher under a known key takes `L + 1` queries, in either direction. -/
theorem hasQueries_cipher (own : Key p) (q : Bool × Block p) : ∃ answer : (IdealQuery p → Block p) → Block p,
    HasQueries answer (p.L + 1) ∧ ∀ P k, answer (idealOracle P k) = bothWays (cipher P own) q := by
  obtain ⟨_ | _, v⟩ := q
  · have backward (ℓ : Fin (p.L + 1)) : ∀ x, ∃ f : (IdealQuery p → Block p) → Block p,
        HasQueries f (ℓ + 1) ∧ ∀ P k, state (P ·) own.1 (f (idealOracle P k)) ℓ = x := by
      induction ℓ using Fin.induction with
      | zero => exact fun x => ⟨_, .query (IdealQuery.inverse 0 x), fun P _ => (P 0).apply_symm_apply x⟩
      | succ ℓ ih =>
        choose f few reaches using ih
        choose before undoes using (lookup_bijective own.1 ℓ).2
        refine fun x => ⟨_, ((HasQueries.query (.inverse ℓ.succ x)).bind fun y => few (before y)).mono (Nat.add_comm ..).le,
          fun P k => ?_⟩
        rw [state_succ, reaches, undoes]
        exact (P ℓ.succ).apply_symm_apply x
    obtain ⟨f, few, reaches⟩ := backward (Fin.last p.L) (whiten own.2 v)
    exact ⟨f, few, fun P k =>
      (cipher P own).eq_symm_apply.2 ((congrArg (whiten own.2) (reaches P k)).trans (whiten_whiten ..))⟩
  · have forward (ℓ : Fin (p.L + 1)) :
        HasQueries (fun O : IdealQuery p → Block p => state (fun ℓ y => O (.round ℓ y)) own.1 v ℓ) (ℓ + 1) := by
      induction ℓ using Fin.induction with
      | zero => exact .query (IdealQuery.round 0 v)
      | succ ℓ ih => exact ih.bind fun x => .query (IdealQuery.round ℓ.succ (lookup own.1 ℓ x))
    exact ⟨_, (forward (Fin.last p.L)).map (whiten own.2), fun _ _ => rfl⟩

/-- The naming `σ`, changed so that the secret key `k` gets the spare handle `σ (0, 1)`. -/
def plant (k : Key p) (σ : Naming p) : Naming p := (Equiv.swap (k, 0) (0, 1)).trans σ

theorem plant_involutive (k : Key p) : Involutive (plant k) := fun σ => Equiv.ext fun x => by simp [plant]

/-- The key that a query concerns. A query to a round permutation concerns none, so any key will do for it. -/
def concerns (σ : Naming p) : CompilerQuery p → Key p
  | .inl (k, _) => k
  | .inr (.inl _, _) => 0
  | .inr (.inr h, _) => (σ.symm h).1

/-- Whoever knows `σ` can answer every query that does not concern the secret key. -/
theorem hasQueries_answer (σ : Naming p) (x : CompilerQuery p) : ∃ answer : (IdealQuery p → Block p) → F2,
    HasQueries answer (p.L + 1) ∧ ∀ P k, concerns σ x ≠ k → answer (idealOracle P k) = World.answer (P, plant k σ) x := by
  have pass (q : IdealQuery p) (i : Fin p.n) : HasQueries (fun O : IdealQuery p → Block p => O q i) (p.L + 1) :=
    ((HasQueries.query q).map fun y : Block p => y i).mono (Nat.le_add_left ..)
  obtain ⟨own, i⟩ | ⟨ℓ | h, q, i⟩ := x
  · refine ⟨_, .const (σ (own, 0) i), fun P k (other : own ≠ k) => ?_⟩
    simp [World.answer, plant, Equiv.swap_apply_def, other]
  · obtain ⟨_ | _, y⟩ := q
    exacts [⟨_, pass (.inverse ℓ y) i, fun _ _ _ => rfl⟩, ⟨_, pass (.round ℓ y) i, fun _ _ _ => rfl⟩]
  · by_cases secret : σ.symm h = (0, 1)
    · have named (k : Key p) : ((plant k σ).symm h).1 = k := by simp [plant, secret]
      simp only [World.answer, named]
      obtain ⟨_ | _, y⟩ := q
      · exact ⟨_, pass (.decrypt y) i, fun P k _ =>
          congrFun₂ (invFun_eq_of_injective_of_rightInverse (cipher P k).injective (cipher P k).rightInverse_symm) y i⟩
      · exact ⟨_, pass (.encrypt y) i, fun _ _ _ => rfl⟩
    · obtain ⟨answer, few, correct⟩ := hasQueries_cipher (σ.symm h).1 q
      refine ⟨_, few.map fun y => y i, fun P k other => ?_⟩
      have named : (plant k σ).symm h = σ.symm h :=
        Equiv.swap_apply_of_ne_of_ne (fun same => other (congrArg Prod.fst same)) secret
      simp only [World.answer, named, correct]

/-! ## Unbreakability -/

variable {q : ℕ} {ε : ℝ} (A : Handle p × Addresses p × Entries p → QueryAlg (CompilerQuery p) F2 (Key p))

/-- The adversary `A` finds the key `k`, from its handle and its leakage at the addresses `c`. -/
def Finds (σ : Naming p) : Permutations p × Key p × Addresses p → Prop
  | (P, k, c) => (A (σ (k, 0), c, entries k.1 c)).run (World.answer (P, σ)) = k

variable (few : ∀ x, (A x).AtMost q)
  (hard : ∀ B : Addresses p → Entries p → QueryAlg _ _ (Key p), (∀ c s, (B c s).AtMost (q * (p.L + 1))) → idealSuccess B ≤ ε)
include few hard

/-- The output and the `q` queries are `q + 1` guesses at the key. -/
theorem pr_finds_planted_le (σ : Naming p) :
    ((unif (Permutations p × Key p × Addresses p)).pr fun x => Finds A (plant x.2.1 σ) x) ≤ (q + 1) * ε := by
  choose answer cheap correct using hasQueries_answer σ
  choose B fewer runs using fun (j : Fin (q + 1)) c s =>
    ((few (σ (0, 1), c, s)).withTrace.hasQueries.comp (C := fun O x => answer x O) cheap).map
      fun result => (result.1 :: (result.2.map Prod.fst).map (concerns σ)).getD j 0
  refine le_trans (Law.pr_mono _ ?_)
    ((Law.pr_exists_le_card_mul_const _ fun j => hard (B j) (fewer j)).trans_eq (by rw [Fintype.card_fin, Nat.cast_succ]))
  rintro ⟨P, k, c⟩ finds
  have handle : plant k σ (k, 0) = σ (0, 1) := congrArg σ (Equiv.swap_apply_left ..)
  simp only [Finds, handle] at finds
  simp only [runs, QueryAlg.run_withTrace, QueryAlg.map_fst_trace]
  have length := (few (σ (0, 1), c, entries k.1 c)).length_le fun x => answer x (idealOracle P k)
  generalize A (σ (0, 1), c, entries k.1 c) = tree at finds length
  have guessed : k ∈ (tree.run fun x => answer x (idealOracle P k)) ::
      (tree.asked fun x => answer x (idealOracle P k)).map (concerns σ) :=
    List.mem_cons.2 (or_iff_not_imp_right.2 fun never => finds.symm.trans
      (QueryAlg.run_congr fun x asked => (correct x P k fun hit => never (List.mem_map.2 ⟨x, asked, hit⟩)).symm))
  obtain ⟨j, lt, found⟩ := List.getElem_of_mem guessed
  exact ⟨⟨j, lt.trans_le (by simpa using length)⟩, (List.getD_eq_getElem _ _ lt).trans found⟩

/-- On average over the oracle, the compiler is as hard to break as the program of Theorem 7.1, up to a factor `q + 1`. -/
theorem ex_breaks_compiler_le :
    ((unif (World p)).ex fun w => w.compiler.leakage.pr fun z => (A z.1).run w.answer = z.2) ≤ (q + 1) * ε := by
  have coins (w : World p) : (w.compiler.leakage.pr fun z => (A z.1).run w.answer = z.2) =
      (unif (Key p × Addresses p)).pr fun x => Finds A w.2 (w.1, x) := by
    change ((unif ((Str 0 × Key p × Str 0) × Addresses p)).pr fun x => Finds A w.2 (w.1, x.1.2.1, x.2)) = _
    rw [pr_unif_prod, ex_unif_pair, pr_unif_prod (Ξ := Key p)]
    simp only [Law.ex_const, ex_unif_pair (Ξ := Key p)]
  calc _ = (unif (Naming p)).ex fun σ => (unif _).pr (Finds A σ) := by
        rw [Law.ex_congr _ coins, ex_unif_pair, Law.ex_comm]
        exact Law.ex_congr _ fun σ => (pr_unif_prod (Finds A σ)).symm
    _ = (unif _).ex fun x => (unif (Naming p)).pr fun σ => Finds A σ x := Law.ex_comm ..
    _ = (unif _).ex fun x => (unif (Naming p)).pr fun σ => Finds A (plant x.2.1 σ) x :=
        Law.ex_congr _ fun x => (pr_unif_comp (law_bijective (plant_involutive x.2.1).bijective) (Finds A · x)).symm
    _ = (unif (Naming p)).ex fun σ => (unif _).pr fun x => Finds A (plant x.2.1 σ) x := Law.ex_comm ..
    _ ≤ _ := Law.ex_le_const _ (pr_finds_planted_le A few hard)

end WhiteBox.Ideal
