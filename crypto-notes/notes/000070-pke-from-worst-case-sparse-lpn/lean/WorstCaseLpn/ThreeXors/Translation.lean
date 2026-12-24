import WorstCaseLpn.Definitions.Labels
import WorstCaseLpn.Generator.Basic
import WorstCaseLpn.HardMatrix.Basic
import WorstCaseLpn.ThreeXors.Rational
import Shared.Cryptography.Spaces
import Shared.Probability.Triangular
import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.Paper.Translation.Assumptions

/-! # Our objects are those of Three XORs

The lemmas that we quote from Three XORs are stated in the working definitions of its proof, whose circuits and distributions are
in the namespace `Pke`. There a generator is a `Gen`, a hard matrix is a `Src`, and a hard planted distribution is a `Lock`. Its
hint problem is written with lists of outcomes. The translation changes no size and no advantage. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Finset

variable {n l T S : ℕ} {ε : ℝ}

/-! ## Circuits and probabilities -/

/-- The same presentation as bits. -/
abbrev sameBits (X : Type) [Bits X] : Pke.Bits X := ⟨Idx X, bit⟩

theorem hasCirc_same {X Y : Type} [Bits X] [Bits Y] (f : X → Y) : @Pke.HasCirc X Y (sameBits X) (sameBits Y) f S ↔ HasCirc f S := by
  refine exists_congr fun n => and_congr_right' (exists_congr fun wires => and_congr_left' ⟨fun gates => ?_, fun gates => ?_⟩)
  all_goals induction gates with
    | start => exact .start
    | gate op _ left right earlier => exact .gate op earlier left right

theorem pr_same {Ω : Type} [Finite Ω] [Nonempty Ω] (E : Ω → Prop) : (Pke.unif Ω).pr E = (unif Ω).pr E := by
  classical
  have _ := Fintype.ofFinite Ω
  rw [Pke.pr_unif, pr_unif]

theorem indist_same {Ω X : Type} [Finite Ω] [Nonempty Ω] [Bits X] [Finite X] [Nonempty X] {f : Ω → X}
    (alike : Indist S ε (law f) (unif X)) : @Pke.Indist X (sameBits X) S ε (Pke.law f) (Pke.unif X) := fun D small => by
  rw [Pke.pr_law, pr_same, pr_same]
  exact alike D ((hasCirc_same D).1 small)

/-! ## Generators and hard matrices -/

theorem HasGenerator.gen (h : HasGenerator l T S ε) : LongLabels.Gen l (2 * l) T S ε := by
  obtain ⟨W, _, _, index, G, short, small, secure⟩ := h
  obtain ⟨Index, _, _, _, entry, length, wires, secure⟩ := exists_uniform_index _ secure
  exact ⟨Index, sameBits Index, inferInstance, inferInstance, fun p => G (entry p.1, p.2), length.trans_le short,
    (hasCirc_same _).2 (small.comp_proj ((wires.comp IsProj.id.fst).prodMk IsProj.id.snd)), indist_same secure⟩

/-- A position below `2 ^ u` is written with `u` binary digits. -/
theorem exists_digits (u : ℕ) : ∃ digits : Fin (2 ^ u) ≃ Str u, IsProj digits :=
  ⟨finFunctionFinEquiv.symm, .pi fun t => (IsProj.id (α := Fin (2 ^ u))).bit (t.cast (Nat.clog_pow 2 u one_lt_two).symm)⟩

/-- Noise at the rate `a / (b + 1)` comes from uniform coins. -/
theorem bernoulli_eq_law (I : Type) [Finite I] {a b : ℕ} (le : a ≤ b) :
    bernoulliBits I (a / (b + 1)) = law fun (coins : I → Fin (b + 1)) i => if (coins i).val < a then 1 else 0 := by
  refine (law_eq_bernoulli (X := fun coin : Fin (b + 1) => if coin.val < a then 1 else 0) ?_).symm
  rw [Law.pr_congr _ (F := (· ∈ Iio (⟨a, by omega⟩ : Fin (b + 1)))) (by simp [Fin.lt_def]), pr_unif_mem]
  simp

/-- Proposition 10.2 asks for a rational rate, here `a / (2 a + 1)`, which we reach by adding noise. -/
theorem HardMatrix.src {k u m a : ℕ} {β : ℝ} (h : HardMatrix k (2 ^ u) (Fin (2 ^ m)) β S ε) (noisier : 1 ≤ β * (2 * a + 1)) :
    NoisyParity.Src (fun z : Str k => ∑ j, z j) a (2 * a) u m S T ε := by
  obtain ⟨𝒜, hard⟩ := h.rows (J := Str m) (by simp)
  replace hard : HardWith 𝒜 (bernoulliBits (Str m) (a / ((2 * a : ℕ) + 1))) S ε := by
    refine HardWith.more_noise hard ?_ ?_ <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> push_cast <;> linarith
  obtain ⟨digits, binary⟩ := exists_digits u
  unfold HardWith at hard
  rw [bernoulli_eq_law _ (by omega), ← law_restrict (Ω := F2) digits.injective] at hard
  obtain ⟨Index, _, _, _, entry, -, wires, secure⟩ := exists_uniform_index (S := S) (ε := ε) (index := 𝒜)
    (fun A (seed : (Str u → F2) × (Str m → Fin (2 * a + 1))) i =>
      (∑ j, seed.1 (digits (A i j))) + if (seed.2 i).val < a then 1 else 0) (by simp only [law_prod]; exact hard)
  have positions : IsProj fun w i j => digits (entry w i j) :=
    .pi fun i => .pi fun j => binary.comp ((IsProj.apply j).comp ((IsProj.apply i).comp wires))
  exact ⟨Index, sameBits Index, inferInstance, inferInstance, _, (hasCirc_same _).2 positions.hasCirc, indist_same secure⟩

/-! ## Planted distributions -/

/-- Three XORs draws two uniform labels for each bit of the key, and overwrites the active one. -/
theorem law_labels {V Y : Type} [Finite V] [Finite Y] [Nonempty Y] (c : V → F2) (active : V → Y) :
    law (labels c active) = law fun (both : V → F2 → Y) v b => if b = c v then active v else both v b := by
  rw [← law_comp (law_pi_unif fun v => law_apply (K := fun _ : F2 => Y) (c v + 1))]
  refine law_congr fun both => funext₂ fun v b => ite_congr rfl (fun _ => rfl) fun other => ?_
  exact congrArg (both v) (F2.add_one_eq_of_ne other)

theorem HardPlanted.lock {J : Type} [Finite J] (h : HardPlanted n l T S) (slot : J ≃ Fin l) : AnyPredicate.Lock n J T S := by
  obtain ⟨p, short, φ, draw, small, hard⟩ := h
  choose chance chance_eq using exists_rat_eq_pr (Fin n → F2 → J → F2)
  obtain ⟨r, list, secure⟩ := exists_rational_law (small := (HasCirc · S)) (p := 3 / 4) draw
    (fun q (A : Str p × (Fin n → F2 → J → F2) → Str n) => chance fun both =>
      A (q.1, fun v b => if b = q.2 v then fun j => φ q v (slot j) else both v b) = q.2)
    fun A attacker => by
      simp only [chance_eq]
      rw [abs_of_nonneg (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)]
      refine le_of_eq_of_le (Law.ex_congr _ fun q => ?_)
        (hard (fun seen => A (seen.1, fun v b j => seen.2 v b (slot j))) (attacker.comp_proj (by fun_prop)))
      have same := law_labels q.2 fun v j => φ q v (slot j)
      rw [← law_comp (law_pi_unif fun _ : Fin n => law_restrict (Ω := F2) slot.injective)] at same
      refine (congrArg (Law.pr · fun Y => A (q.1, Y) = q.2) same.symm).trans (Law.pr_congr (unif _) fun inactive => ?_)
      exact iff_of_eq (congrArg (fun Y => A (q.1, Y) = q.2)
        (funext₂ fun v b => (apply_ite (fun (y : Str l) j => y (slot j)) ..).symm))
  have circuit : HasCirc (fun q v j => φ q v (slot j)) T :=
    IsProj.comp_circ (g := fun (y : Fin n → Str l) v j => y v (slot j)) (by fun_prop) small
  refine ⟨Fin (r + 1), Str p, inferInstance, inferInstance, sameBits _, inferInstance, fun w => (list w).1, fun w => (list w).2, _,
    show len (Str p) ≤ T by simpa using short, (hasCirc_same _).2 circuit, fun A attacker => ?_⟩
  simp only [chance_eq] at secure
  rw [pr_same, pr_unif_prod]
  exact le_of_abs_le (secure A ((hasCirc_same A).1 attacker))

/-! ## The hint problem -/

open Bridges ThreeXors.Paper

/-- The proof of Three XORs writes an instance as one string of bits, and counts the outcomes in a list. -/
theorem success_same {s r : ℕ} [NeZero n] (A : Fin (r + 1) → (_ → F2) → F2) (g : Description n s (n * n)) (c : Str n) :
    ThreeXors.prob (ThreeXors.pairs (List.finRange (r + 1)) (ThreeXors.tuples (ThreeXors.tuples (ThreeXors.bits n) 2) n))
      (fun p => A p.1 (ThreeXors.InFull.hintInstance g.flatten c p.2) = ThreeXors.nth c 0) =
    ((law (hintInstance g c)).bind fun seen => law (A · (hintString seen))).pr (· = c 0) :=
  (((describes_finRange (r + 1)).pairs (((describes_bits n).tuples_unif 2).tuples_unif n)).prob_eq _).trans <|
    (Law.pr_prod' ..).trans <| Law.ex_congr (unif (Fin n → F2 → Str n)) fun z => Law.pr_congr (unif (Fin (r + 1))) fun i =>
      iff_of_eq (congrArg₂ (A i · = ·) (hintString_hintInstance g c z).symm (dite_eq_left (NeZero.pos n)))

theorem hintIsHard_same {y L : ℕ} : HintIsHard y L ↔ Generic.HintIsHard y L := by
  have threshold (q : ℚ) : 1 / 2 + 1 / ((2 ^ L : ℕ) : ℚ) ≤ q ↔ 1 / 2 + 1 / 2 ^ L ≤ (q : ℝ) := by
    simp [← Rat.cast_le (K := ℝ)]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨A, ⟨r, C, small, same⟩, solves⟩
    refine ⟨r, fun i z _ => C i (ofHintString z), fun i => (hasCircuit_unit_iff _).2 ((small i).comp_proj isProj_ofHintString),
      fun (code : Str _) (c : Str _) => (threshold _).2 ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g : Description _ _ _, g.flatten = code := ⟨_, Description.flatten_ofString code⟩
    refine (solves g c).trans_eq (.symm ((success_same (fun i z => C i (ofHintString z)) g c).trans ?_))
    simp only [ofHintString_hintString, ← same]
  · rintro ⟨r, C, small, solves⟩
    exact ⟨fun seen => law (C · (hintString seen) ()),
      ⟨r, _, fun i => ((hasCircuit_unit_iff (C i · ())).1 (small i)).comp_proj selects_hintString.isProj, fun _ => rfl⟩,
      fun g c => ((threshold _).1 (solves g.flatten c)).trans_eq (success_same (C · · ()) g c)⟩

end WorstCaseLpn
