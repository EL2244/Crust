import CipherToDecoding.Reduction.Setting
import CipherToDecoding.Programs.Rules

/-!
# A whole key as the seed

Lemma 15.1. A generator turns a key of `n` bits into `n + ℓ` bits and a spare one. Draw many keys. The first is the
seed. The others are written in a row, and the outputs of the first key, the second key and so on are added to this row
as a pad. Each key thus opens a little more than one later key, so the number of known keys doubles every `n / ℓ` steps.
The spare bits form the pad of the seed. This single row takes the place of the paper's binary tree.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Filter Shared

/-- A shallow generator with a public parameter. The key and the parameter may have any joint distribution. -/
structure Generator (n ℓ : ℕ → ℕ) where
  Public : ℕ → Type
  [bits : ∀ s, Bits (Public s)]
  [short : Short Public]
  joint : ∀ s, Law (Str (n s) × Public s)
  run : ∀ s, Str (n s) × Public s → Str (n s + ℓ s) × F2
  program : ∃ size, QuasiPolyBounded size ∧ ∀ s, ProgramSize (run s) (size s)
  hidden : Hidden fun s => (joint s).map fun z => (z.2, run s z)

attribute [instance] Generator.bits Generator.short

namespace Stretch
variable {n ℓ V : ℕ} {P : Type} [NeZero n]

/-- The keys after the first, written in a row. -/
def row (K : Fin V → Str n) (x : ℕ) : F2 :=
  if h : x / n + 1 < V then K ⟨_, h⟩ ⟨x % n, Nat.mod_lt x (NeZero.pos n)⟩ else 0

/-- The part of the row that the key `v` covers. -/
def covered (ℓ : ℕ) (K : Fin V → Str n) (v : Fin V) : Str (n + ℓ) := fun t => row K ((n + ℓ) * v + t)

/-- The place in the row of the bit `i` of the key `u`. -/
def place (u : Fin V) (i : Fin n) : ℕ := n * (u - 1) + i

/-- The key that covers this bit. -/
def parent (ℓ : ℕ) (u : Fin V) (i : Fin n) : Fin V := ⟨place u i / (n + ℓ), Nat.div_lt_of_lt_mul <| by
  have := Nat.mul_le_mul (Nat.le_add_right n ℓ) (show u - 1 + 1 ≤ V by omega)
  rw [Nat.mul_succ] at this
  exact (Nat.add_lt_add_left i.2 _).trans_le this⟩

/-- The output bit that covers it. -/
def slot (ℓ : ℕ) (u : Fin V) (i : Fin n) : Fin (n + ℓ) := ⟨place u i % (n + ℓ), Nat.mod_lt _ (by have := i.2; omega)⟩

theorem covered_parent (K : Fin V → Str n) {u : Fin V} (later : u.val ≠ 0) (i : Fin n) :
    covered ℓ K (parent ℓ u i) (slot ℓ u i) = K u i := by
  have key : place u i / n + 1 = u := by rw [place, Nat.mul_add_div (NeZero.pos n), Nat.div_eq_of_lt i.2]; omega
  have bit : place u i % n = i := by rw [place, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  refine (congrArg (row K) (Nat.div_add_mod _ _)).trans ?_
  simp only [row, key, bit, u.2, dite_true]

/-- A key covers only later keys. -/
theorem covered_congr {K K' : Fin V → Str n} {v : Fin V} (same : ∀ u : Fin V, v.val < u → K u = K' u) :
    covered ℓ K v = covered ℓ K' v := by
  funext t
  refine dite_congr rfl (fun h => congrFun (same _ (Nat.lt_succ_of_le ?_)) _) fun _ => rfl
  rw [Nat.le_div_iff_mul_le (NeZero.pos n), add_mul, mul_comm]
  omega

/-- The seed, the public parameters and the padded row. -/
abbrev Input (n ℓ V : ℕ) (P : Type) : Type := Str n × (Fin V → P) × (Fin V → Str (n + ℓ))

variable (G : Str n × P → Str (n + ℓ) × F2)

/-- Decrypt the whole row under the present guesses for the keys. -/
def improve (z : (Fin V → Str n) × Input n ℓ V P) (u : Fin V) (i : Fin n) : F2 :=
  if u.val = 0 then z.2.1 i
  else (G (z.1 (parent ℓ u i), z.2.2.1 (parent ℓ u i))).1 (slot ℓ u i) + z.2.2.2 (parent ℓ u i) (slot ℓ u i)

/-- The guesses after `k` steps. -/
def guesses : ℕ → Input n ℓ V P → Fin V → Str n
  | 0, z => fun _ => z.1
  | k + 1, z => improve G (guesses k z, z)

/-- What is published. -/
def text (ω : Fin V → Str n × P) : (Fin V → P) × (Fin V → Str (n + ℓ)) :=
  (fun v => (ω v).2, fun v => (G (ω v)).1 + covered ℓ (fun u => (ω u).1) v)

/-- After `k` steps, the first `(1 + ℓ / n) ^ k` keys are known. -/
theorem guesses_eq (pos : 0 < V) (ω : Fin V → Str n × P) (k : ℕ) (u : Fin V) (early : u * n ^ k < (n + ℓ) ^ k) :
    guesses G k ((ω ⟨0, pos⟩).1, text G ω) u = (ω u).1 := by
  induction k generalizing u with
  | zero => exact congrArg (fun v => (ω v).1) (Fin.ext (by simp at early; exact early.symm))
  | succ k ih => ?_
  funext i
  rw [guesses, improve]
  split_ifs with first
  · exact congrArg (fun v => (ω v).1 i) (Fin.ext first.symm)
  have closer : parent ℓ u i * (n + ℓ) ≤ u * n := (Nat.div_mul_le_self _ _).trans <| by
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero first
    rw [place, ha, Nat.succ_sub_one, Nat.succ_mul, mul_comm]
    exact Nat.add_le_add_left i.2.le _
  have known := ih (parent ℓ u i) <| Nat.lt_of_mul_lt_mul_right (a := n + ℓ) <|
    lt_of_le_of_lt (by rw [mul_right_comm, pow_succ', ← mul_assoc]; exact Nat.mul_le_mul_right _ closer) early
  dsimp only
  rw [known]
  exact (add_add_cancel_left _ (covered ℓ (fun v => (ω v).1) (parent ℓ u i) (slot ℓ u i))).trans
    (covered_parent (ℓ := ℓ) (fun v => (ω v).1) first i)

omit [NeZero n] in
/-- The number of known keys doubles in `n / ℓ + 1` steps, by Bernoulli's inequality. -/
theorem two_mul_pow_le (pos : 0 < ℓ) : 2 * n ^ (n / ℓ + 1) ≤ (n + ℓ) ^ (n / ℓ + 1) := by
  refine le_trans ?_ (pow_add_mul_le_add_pow n.zero_le (Nat.zero_le _) _)
  rw [Nat.cast_id, Nat.add_sub_cancel, pow_succ]
  linarith [Nat.mul_le_mul_left (n ^ (n / ℓ)) (Nat.lt_mul_div_succ n pos).le]

/-- After `log V` doublings, all keys are known. -/
theorem guesses_final (stretch : 0 < ℓ) (pos : 0 < V) (ω : Fin V → Str n × P) (u : Fin V) :
    guesses G ((n / ℓ + 1) * Nat.clog 2 V) ((ω ⟨0, pos⟩).1, text G ω) u = (ω u).1 := by
  refine guesses_eq G pos ω _ u ?_
  rw [pow_mul, pow_mul]
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left (two_mul_pow_le stretch) _)
  rw [mul_pow]
  have := NeZero.pos n
  exact Nat.mul_lt_mul_of_pos_right (u.2.trans_le (Nat.le_pow_clog one_lt_two V)) (by positivity)

/-- The size of a program for one step, if the generator has a program of size `c`. -/
def stepSize (n V c : ℕ) : ℕ := 1 + (V + 1) * (1 + (n + 1) * (1 + 3 * (c + 1)))

theorem programSize_guesses [Bits P] {c : ℕ} (h : ProgramSize G c) (k : ℕ) :
    ProgramSize (guesses (V := V) G k) ((V * n + 1) * (2 * stepSize n V c + 2) ^ k) := by
  rw [stepSize]
  refine ProgramSize.iterate (step := fun _ => improve G)
    ((ProgramSize.affine (IsProj.isAffine (.pi fun _ => IsProj.id.fst))).mono (by simp))
    (fun _ _ => .pi (by simp) fun u => .pi (by simp) fun i => ?_) fun _ _ _ => rfl
  unfold improve
  split_ifs
  · exact (ProgramSize.bit (IsProj.isAffine (by fun_prop))).mono (by omega)
  · have output : ProgramSize (fun z => (G z).1 (slot ℓ u i)) c :=
      HasProgram.reindex h fun _ : Unit => (.inl ⟨slot ℓ u i, ()⟩ : (Σ _ : Fin (n + ℓ), Unit) ⊕ Unit)
    exact (output.comp_affine
      (f := fun z : (Fin V → Str n) × Input n ℓ V P => (z.1 (parent ℓ u i), z.2.2.1 (parent ℓ u i)))
      (IsProj.isAffine (by fun_prop))).add (.bit (IsProj.isAffine (by fun_prop)))

end Stretch

open Stretch

variable {n ℓ : ℕ → ℕ} [∀ s, NeZero (n s)] (G : Generator n ℓ) {I : ℕ → Type} [∀ s, Fintype (I s)]

/-- Find all the keys from the seed and the text, and output their spare bits. There is one key for each index. -/
def Generator.read (s : ℕ) (z : Input (n s) (ℓ s) (Fintype.card (I s)) (G.Public s)) (i : I s) : F2 :=
  (G.run s (guesses (G.run s) ((n s / ℓ s + 1) * Nat.clog 2 (Fintype.card (I s))) z (Fintype.equivFin (I s) i),
    z.2.1 (Fintype.equivFin (I s) i))).2

/-- Each step multiplies the size of the program by a quasi-polynomial, and there are about `n / ℓ` steps. -/
theorem Generator.smallProgram_read (poly : PolyBounded n) (steps : Small fun s => 2 ^ (n s / ℓ s))
    (pad : PolyBounded fun s => Fintype.card (I s)) : SmallProgram (G.read (I := I)) := by
  obtain ⟨c, quasi, program⟩ := G.program
  let V (s) := Fintype.card (I s)
  let spare (s) (z : (Fin (V s) → Str (n s)) × Input (n s) (ℓ s) (V s) (G.Public s)) (i : I s) : F2 :=
    (G.run s (z.1 (Fintype.equivFin (I s) i), z.2.2.1 (Fintype.equivFin (I s) i))).2
  have output (s) : ProgramSize (fun z => (G.run s z).2) (c s) :=
    HasProgram.reindex (program s) fun _ : Unit => (.inr () : (Σ _ : Fin (n s + ℓ s), Unit) ⊕ Unit)
  have last (s) : ProgramSize (spare s) (1 + (V s + 1) * c s) :=
    .pi le_rfl fun i => (output s).comp_affine (IsProj.isAffine (by fun_prop))
  have step : QuasiPolyBounded fun s => stepSize (n s) (V s) (c s) :=
    (QuasiPolyBounded.const 1).add <| pad.quasiPolyBounded.succ.mul <| .add (.const 1) <|
      poly.quasiPolyBounded.succ.mul <| .add (.const 1) <| .mul (.const 3) quasi.succ
  obtain ⟨e, polylog, step⟩ := quasiPolyBounded_iff.1 (((QuasiPolyBounded.const 2).mul step).add (.const 2))
  have loop : Small fun s => (2 * stepSize (n s) (V s) (c s) + 2) ^ ((n s / ℓ s + 1) * Nat.clog 2 (V s)) :=
    (((steps.mul (.const 2)).pow_polylog polylog).pow_polylog (.clog pad.quasiPolyBounded 2)).mono fun s =>
      (Nat.pow_le_pow_left (step s) _).trans_eq (by simp only [← pow_succ, ← pow_mul, V]; congr 1; ring)
  have := Small.of_quasiPoly quasi
  have : Small V := .of_poly pad
  exact .intro (.of_forall fun s => ((last s).subst
    (programSize_guesses (G.run s) (program s) ((n s / ℓ s + 1) * Nat.clog 2 (V s)))).hasProgram)

variable [∀ s, Nonempty (I s)]

/-- The outputs are replaced by uniform strings from the first key on, since each is added only to later keys. -/
theorem Generator.hidden_spare_bits (small : Small fun s => n s + ℓ s) [Few I] :
    Hidden fun s => ((G.joint s).iid (Fin (Fintype.card (I s)))).map fun ω =>
      (text (G.run s) ω, fun i => (G.run s (ω (Fintype.equivFin (I s) i))).2) := by
  have := Few.fin (Few.card I) fun _ => Fintype.card_pos
  have := Few.fin small.feasible fun s => Nat.add_pos_left (NeZero.pos (n s)) _
  have all := Hidden.triangular (J := fun s => Fin (Fintype.card (I s))) (μ := fun s _ => G.joint s)
    (x := fun _ _ z => z.2) (y := fun s _ => G.run s) (fun _ v => v.val)
    (fun s ω v => (covered (ℓ s) (fun u => (ω u).1) v, 0))
    (fun s v ω ω' same => by rw [covered_congr fun u hu => congrArg Prod.fst (same u hu)]) fun _ => G.hidden
  refine .of_alike_prod (π := fun s => (((G.joint s).iid _).map fun ω v => (ω v).2).prod (unif _)) <|
    (Alike.map all (f := fun s p => ((p.1, fun v => (p.2 v).1), fun i => (p.2 (Fintype.equivFin (I s) i)).2))
      (.proj fun _ => by fun_prop)).congr (fun s => ?_) fun s => Law.ext' fun φ => ?_
  · rw [Law.map_map]
    exact Law.map_congr _ fun ω => by simp [text]
  · rw [unif_fun _ (_ × F2), ← unif_prod_unif, Law.iid.eq_def (Law.prod _ _), Law.pi_prod, unif_fun _ (Str _),
      unif_fun (I s) F2, Law.iid.eq_def _ (I s),
      ← Law.pi_map_comp (fun _ => unif F2) (Fintype.equivFin (I s)).injective]
    rfl

/-- **Lemma 15.1.** The key of a generator is a seed, if `n / ℓ` is at most `s ^ a` for some `a < 1`. -/
theorem Generator.seed {ξ : ℝ} (poly : PolyBounded n) (pos : ∀ s, 0 < ℓ s) (le : ∀ s, ℓ s ≤ n s)
    (length : ∀ᶠ s : ℕ in atTop, n s ≤ (s : ℝ) ^ ξ) (steps : Small fun s => 2 ^ (n s / ℓ s))
    (pad : PolyBounded fun s => Fintype.card (I s)) (G : Generator n ℓ) : Nonempty (Seed ξ I) := by
  have : Few I := .of_card (Small.of_poly pad).feasible
  have small : Small fun s => n s + ℓ s := .of_poly (poly.add (poly.mono le))
  have := Few.fin (Few.card I) fun _ => Fintype.card_pos
  have := Few.fin small.feasible fun s => Nat.add_pos_left (NeZero.pos (n s)) _
  refine ⟨{
    length := n
    Text := fun s => (Fin (Fintype.card (I s)) → G.Public s) × (Fin (Fintype.card (I s)) → Str (n s + ℓ s))
    joint := fun s => ((G.joint s).iid (Fin (Fintype.card (I s)))).map fun ω =>
      ((ω ⟨0, Fintype.card_pos⟩).1, text (G.run s) ω, fun i => (G.run s (ω (Fintype.equivFin (I s) i))).2)
    read := G.read
    length_le := length
    program := G.smallProgram_read poly steps pad
    hidden := G.hidden_spare_bits small
    correct := .of_forall fun s => ?_ }⟩
  rw [Law.pr_map, Law.pr_eq_one _ fun ω => funext fun i => ?_]
  · norm_num
  exact congrArg (fun K => (G.run s (K, _)).2) (guesses_final (G.run s) (pos s) _ ω _)

end CipherToDecoding
