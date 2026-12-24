import LossyFunctions.Sorting.Regular
import LossyFunctions.Hybrids.Hardness
import LossyFunctions.Setting.Permutations
import LossyFunctions.Setting.Passage

/-!
# From the collision problem to lossy keys

Proposition 7.5. An instance of the collision problem is extended with bits that it copies and bits that it ignores.
Depending on the answer, it now loses `j` bits or `j + 1`, and by Theorem 7.4 it passes for a key that loses as many. So
an attacker who noticed the loss of one more bit would solve every instance.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

/-- Keep the first `c` bits, and pad with zeros. The paper's `Trunc j` is the case `c = v - j`. -/
def truncation {v m : ℕ} (c : ℕ) (w : Str v) : Str m := fit m (fit c w)

/-- Keeping the first `ℓ + c` bits is keeping the row and `c` bits in it. -/
theorem sameFibers_cut {n ℓ v c m : ℕ} (hn : n = ℓ + v) (cm : c ≤ m) :
    SameFibers (fit (ℓ + c) : Str n → _) fun x => inEveryRow (fun w => fit m (fit c w)) (cut ℓ v x) := by
  subst hn
  intro x x'
  simp only [inEveryRow, cut, fit_self, Option.some.injEq, Prod.mk.injEq, true_and, (fit_injective cm).eq_iff]
  rw [fit_eq_iff, fit_eq_iff]
  exact ⟨fun h => ⟨funext fun j => h _ (Nat.lt_add_right _ j.2), fun j hj => h _ (Nat.add_lt_add_left hj _)⟩,
    fun h => Fin.addCases (fun j _ => congrFun h.1 j) fun j hj => h.2 j (Nat.lt_of_add_lt_add_left hj)⟩

/-- The bits of `w` from position `a` up to position `c`, with zeros elsewhere. -/
def bitsBetween {v : ℕ} (a c : ℕ) (w : Str v) : Str v := fun j => if a ≤ j.val ∧ j.val < c then w j else 0

theorem bitsBetween_eq_iff {v a c : ℕ} {w w' : Str v} :
    bitsBetween a c w = bitsBetween a c w' ↔ ∀ j : Fin v, a ≤ j.val → j.val < c → w j = w' j := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  by_cases low : a ≤ j.val <;> by_cases high : j.val < c <;> simp [bitsBetween, low, high]

theorem append_eq_append_iff {a b : ℕ} {x x' : Str a} {y y' : Str b} :
    Fin.append x y = Fin.append x' y' ↔ x = x' ∧ y = y' :=
  ((Fin.appendEquiv a b).apply_eq_iff_eq (x := (x, y)) (y := (x', y'))).trans Prod.mk_inj

instance : Nonempty AnyCircuit := ⟨⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩⟩

variable [Regime] {u ℓ r n k size s : Scale} {v c : Index → ℕ}

/-- A small circuit that is given an instance extends it to `v` input bits, of which the last `v - c` are ignored. -/
theorem exists_extended_instance (uℓ : u ≪ ℓ) (le : ℓ ≤ s) (hv : Poly s v) (hc : ∀* i, ℓ i ≤ c i ∧ c i ≤ v i) :
    ∃ E : ∀ i, Str (u i) → Str (v i) → Str (ℓ i + v i), Small₂ s E ∧ ∀* i, ∀ (f : AnyCircuit) (d : ℕ),
      Regular d f.run → codeLength f ≤ u i → Regular (d * 2 ^ (v i - c i)) (E i (input (u i) f)) := by
  obtain ⟨M, inputs, U, hinputs, hU, spec⟩ := exists_universal (u := u) (s := u) (fun p : AnyCircuit × ℕ => p.1)
    (PTime.polyTime (by ptime)) le_rfl
  refine ⟨fun i a w => Fin.append (fit (ℓ i) (U i a (fit (M i) w))) (bitsBetween (inputs i a) (c i) w), by small, ?_⟩
  filter_upwards [hc, hU.cod.length.le uℓ] with i hc fits f d regular short
  obtain ⟨ins, outs, count, run⟩ := spec i f short
  refine regular.extend (ins.trans (by omega)) hc.2 fun w w' => ?_
  simp only [append_eq_append_iff, bitsBetween_eq_iff, (fit_injective fits).eq_iff]
  rw [run, run, count, (fit_injective outs).eq_iff, fit_fit (.inr ins), fit_fit (.inr ins)]

variable [Attackers]

/-- The first `ℓ` bits of an input can be read as the name of a row. A truncation is then the same in every row. -/
theorem Blind.exists_rows {F : ∀ i, (Str (n i) → Str (2 * n i - 1)) → ℝ} (hF : Blind n F) (ℓn : ℓ ≪ n) :
    ∃ G : ∀ i, (Str (ℓ i) × Str (n i - ℓ i) → Option (Str (ℓ i) × Bool × Str (ℓ i + (n i - ℓ i)))) → ℝ, Blind n G ∧
      ∀ c : Index → ℕ, (∀* i, ℓ i + c i ≤ n i) →
        (fun i => F i (truncation (ℓ i + c i))) ~[n] fun i => G i (inEveryRow (truncation (c i))) := by
  have room : ∀* i, ℓ i + 3 ≤ n i := Poly.le (by small) ℓn
  obtain ⟨e, he, inj⟩ := Short.exists_string (s := n) (N := fun i => 2 * n i - 1)
    (X := fun i => Option (Str (ℓ i) × Bool × Str (ℓ i + (n i - ℓ i)))) (by small) (by small)
  replace inj : ∀* i, Injective (e i) := room.mono fun i h => inj i (by simp; omega)
  have rows := hF.recode (d := fun i => cut (ℓ i) (n i - ℓ i)) (by small) he
    (room.mono fun i h => cut_bijective (by omega)) inj
  refine ⟨_, rows, fun c hc => ?_⟩
  have : Poly n c := (Poly.scale le_rfl).of_le (hc.mono fun _ h => by omega)
  refine hF.names _ _ (by small) (by small) ?_
  filter_upwards [hc, inj] with i hc inj x x'
  exact (fit_injective (by omega)).eq_iff.trans ((sameFibers_cut (by omega) (by omega) x x').trans inj.eq_iff.symm)

variable [HasGenerator]

section
variable {F : ∀ i, (Str (ℓ i) × Str (v i) → Option (Str (ℓ i) × Bool × Str (ℓ i + v i))) → ℝ}

/-- Theorem 7.4 in the paper's form: a regular table passes for the truncation that loses as many bits. -/
theorem Blind.near_truncation (hF : Blind s F) (uℓ : u ≪ ℓ) (le : ℓ ≤ s) {f : ∀ i, Str (v i) → Str (ℓ i + v i)}
    (hf : Small s f) (regular : ∀* i, c i ≤ v i ∧ Regular (2 ^ (v i - c i)) (f i)) :
    (fun i => F i (inEveryRow (f i))) ~[u] fun i => F i (inEveryRow (truncation (c i))) := by
  have : Poly s c := hf.dom.length.of_le (regular.mono fun _ h => h.1)
  exact hF.near_of_regular uℓ le (by simp) hf (by small) (regular.mono fun _ h => h.2)
    (regular.mono fun i h => (regular_fit h.1).congr fun _ _ => (fit_injective (by omega)).eq_iff.symm)

/-- If the collision problem is hard, then the loss of one more bit goes unnoticed, as long as an instance fits into the
`c` bits that are kept. -/
theorem Blind.alike_one_bit (hF : Blind s F) (hard : HardAt u collisionProblem) (uℓ : u ≪ ℓ) (le : ℓ ≤ s)
    (hv : Poly s v) (hc : ∀* i, ℓ i ≤ c i ∧ c i < v i) :
    Alike (fun i => F i (inEveryRow (truncation (c i + 1)))) fun i => F i (inEveryRow (truncation (c i))) := by
  obtain ⟨E, hE, regular⟩ := exists_extended_instance (c := fun i => c i + 1) uℓ le hv (hc.mono fun _ h => by omega)
  refine hard.alike (hF.observer (fun i a => inEveryRow (E i a)) (by small))
    (fun f oneToOne => (hF.near_truncation uℓ le (by small) ?_).alike)
    fun f twoToOne => (hF.near_truncation uℓ le (by small) ?_).alike
  · filter_upwards [hc, regular, oneToOne] with i hc regular h
    exact ⟨hc.2, by simpa only [one_mul] using regular (f i) 1 h.1 h.2⟩
  · filter_upwards [hc, regular, twoToOne] with i hc regular h
    rw [show v i - c i = v i - (c i + 1) + 1 by omega, pow_succ']
    exact ⟨hc.2.le, regular (f i) 2 h.1 h.2⟩

end

/-- To an observer that is blind to swaps and names, keeping `r` bits and keeping all `n` are alike. -/
theorem Blind.alike_truncations {F : ∀ i, (Str (n i) → Str (2 * n i - 1)) → ℝ} (hF : Blind n F)
    (hard : HardAt u collisionProblem) (ur : u ≪ r) (rn : r ≤ n) :
    Alike (fun i => F i (truncation (r i))) fun i => F i (truncation (n i)) := by
  obtain ⟨ℓ, uℓ, ℓr⟩ := ur.exists_between
  obtain ⟨G, hG, rows⟩ := hF.exists_rows (ℓr.trans_le rn)
  have step (c : Index → ℕ) (hc : ∀* i, ℓ i ≤ c i ∧ c i < n i - ℓ i) :
      Alike (fun i => F i (truncation (ℓ i + c i))) fun i => F i (truncation (ℓ i + (c i + 1))) :=
    (rows c (hc.mono fun _ h => by omega)).alike.trans
      ((hG.alike_one_bit hard uℓ (by small) (by small) hc).symm.trans
        (rows (fun i => c i + 1) (hc.mono fun _ h => by omega)).alike.symm)
  -- The kept bits have room for the name of a row and for an instance, so the others can be restored one at a time.
  have room : ∀* i, 2 * ℓ i ≤ r i ∧ r i ≤ n i := (Poly.le (by small) ℓr).and rn
  refine (Alike.chain (m := fun i => n i - r i) (fun i j => F i (truncation (r i + j))) (by small)
    fun j hj => ?_).of_le_mul (.const 1) (room.mono fun i h => by simp [Nat.add_sub_cancel' h.2])
  refine (step (fun i => r i + j i - ℓ i) ((room.and hj).mono fun _ h => by omega)).of_le_mul (.const 1) ?_
  filter_upwards [room] with i room
  rw [← add_assoc (ℓ i), Nat.add_sub_cancel' (by omega), Nat.cast_one, one_mul, add_assoc]

/-- **Proposition 7.5.** If the collision problem is hard in the worst case, lossy keys and injective keys are alike. -/
theorem keeping_alike (setting : Setting u r n k size) {P : PermutableFamily} (hP : P.Hides)
    (hard : HardAt u collisionProblem) {F : ∀ i, (Str (n i) → Str (2 * n i)) → ℝ} (hF : Observer k F) :
    Alike (fun i => (unif (Str (k i) × Str (k i))).ex fun K => F i (keeping P (fun _ => r i) (n i) (k i) K))
      fun i => (unif (Str (k i) × Str (k i))).ex fun K => F i (keeping P (fun _ => n i) (n i) (k i) K) := by
  have hπ := hP.isPermutable (m := fun i => n i) setting.nk (by small)
  have hσ := hP.isPermutable (m := fun i => 2 * n i) setting.nk (by small)
  have blind := blind_scrambled (m := fun i => 2 * n i - 1) hπ hσ setting.nk.le (by small)
    (n.two_le.mono fun i h => by omega) hF
  refine (blind.alike_truncations hard setting.ur setting.rn).of_le_mul (.const 1) ?_
  filter_upwards [Scale.le_def.1 setting.rn] with i rn
  have pad {c : ℕ} (h : c ≤ n i) (y : Str c) : fit (2 * n i) (fit (2 * n i - 1) y) = fit (2 * n i) y :=
    fit_fit (.inl (by omega)) y
  simp only [permuteInputs, permuteOutputs, truncation, pad rn, pad le_rfl, ex_unif_pair, Nat.cast_one, one_mul]
  exact le_rfl

end LossyFunctions
