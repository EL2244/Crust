import PlantedXor.FreshNoise.Garbling
import PlantedXor.FreshNoise.RowIdentities

/-!
# From the code to uniform matrices (Lemma 16.1)

The code is a bridge from short strings to long families. We encode one more instance of planted XOR with it, and its
noisy codewords pass for uniform families. After this step the code is gone.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

variable {D : ℕ} {α : Type} [Setting D α]

section
variable {K V : α → Type} [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (V a)] [∀ a, AddCommGroup (V a)]
  [∀ a, Module F2 (V a)] [∀ a, Finite (V a)] {𝓛 : ∀ a, Law (K a → V a)} {χ : ∀ a, Law (V a)} {w : ℕ}

/-- The encoding of a planted instance looks like that of a uniform one, which consists of independent noisy codewords. -/
theorem HidesCodewords.encoding_alike (h : HidesCodewords 𝓛 χ) (hK : Sized K w) (hw : Admissible α w)
    (add : PAdd code V) (uniform : PUniform code V) :
    (fun a => (plantedSum (K a → F2) (strings w a) (summands w a)).bind (encodeInstance (𝓛 a) (χ a))) ≈ₕ
      fun _ => unif _ := by
  have h𝓛 := h.sampled
  have hχ := h.sampled_noise
  have listed := hK.listed
  have rows : (fun a => (unif _).bind (encodeInstance (M := strings w a) (𝓛 a) (χ a))) ≈ₕ fun a =>
      (𝓛 a).bind fun L => (unif (Fin (strings w a) → V a)).bind fun W => (noisyCodeword (χ a) L).map fun y => (W, y) :=
    Hybrid.use (h.many (.fin (Setting.ptime_strings w)) add uniform)
      (fun a _ p => (noisyCodeword (χ a) p.1).map fun y => (p.2, y)) (.of_forall fun _ _ => unif_bind_encodeInstance _ _)
      (.of_forall fun _ _ => rfl)
  refine ((Hybrid.process (plantedSum_alike hK hw) (fun a _ x => encodeInstance (𝓛 a) (χ a) x) (by fast)).trans
    rows).trans ?_
  refine Hybrid.use h.alike (fun a _ p => law fun W : Fin (strings w a) → V a => (W, p.2))
    (.of_forall fun a _ => Law.bind_congr (𝓛 a) fun L => Law.bind_comm (unif _) (noisyCodeword (χ a) L) _)
    (.of_forall fun a _ => Law.ext' fun φ => ?_)
  simp only [Law.ex_bind, Law.ex_prod, ex_law, Law.ex_const, ex_unif_pair]
  exact Law.ex_comm _ _ _

/-- **Step 1.** A noisy sum of a few uniform rows looks uniform, with the sizes of one instance of planted XOR. -/
theorem HidesCodewords.noisySum_alike (h : HidesCodewords 𝓛 χ) (hK : Sized K w) (two : 2 ≤ w)
    (admissible : w < longest α) (add : PAdd code V) (uniform : PUniform code V) :
    (fun a => withNoisySum (M := strings (w + 1) a) (χ a) (summands (w + 1) a) fun _ _ => unif _) ≈ₕ fun _ => unif _ := by
  have hχ := h.sampled_noise
  have listed := hK.listed
  have extra := (Sized.const_mul (α := α) 2 1).mono two
  have h' := h.append listed extra.listed add uniform
  -- The rows that are not chosen are noisy codewords and nothing else, so they may be replaced by uniform ones.
  have others := Hybrid.process (h'.many (.fin (Setting.ptime_strings (w + 1))) add uniform)
    (fun a _ p => withNoisySum (χ a) (summands (w + 1) a) fun z E => chosenRows p.1 p.2 z E) (by fast)
  have encoded := Hybrid.congr (h'.encoding_alike (hK.sum extra) ⟨w.succ_pos, admissible⟩ add uniform)
    (fun a _ => (plantedSum_bind_encodeInstance _ (χ a)).symm) fun _ _ => rfl
  -- The chosen rows are then statistically close to uniform.
  refine (Hybrid.statistical (.const 1) (.of_forall fun a _ => ?_)).trans (others.symm.trans encoded)
  refine (close_withNoisySum (𝓛 a) (χ a) (summands_le_strings _ a)).symm.mono ?_
  calc _ ≤ (2 : ℝ) ^ q a / 2 ^ Fintype.card (Fin (2 * q a ^ 1)) := by gcongr; exacts [one_le_two, summands_le _ a]
    _ = _ := by simp [two_mul, pow_add]

end

/-- The conclusion of Theorem 10.1, as a sequence of hybrids. -/
def RowsLookUniform (n J m t r : α → ℕ) : Prop := (fun a => noisyRows (n a) (J a) (m a) (t a) (r a)) ≈ₕ fun _ => unif _

namespace RowsLookUniform
variable {n J J' m t t' r r' : α → ℕ}

theorem more_noise (h : RowsLookUniform n J m t r) (le : ∀ᶠ a in large α, r a ≤ r' a) (hn : PTime code n)
    (hm : PTime code m) (hr : PTime code r) (hr' : PTime code r') : RowsLookUniform n J m t r' :=
  Hybrid.use h (fun a _ x => addNoise (noiseFamily (n a) (m a) (r' a - r a)) x)
    (le.mono fun _ le _ => (noisyRows_bind_addNoise.trans (by rw [Nat.add_sub_cancel' le])).symm)
    (.of_forall fun _ _ => (unif_bind_addNoise _).symm)

theorem more_rows (h : RowsLookUniform n J m t r)
    (room : ∀ᶠ a in large α, t a ≤ J a ∧ t a ≤ t' a ∧ J a + (t' a - t a) ≤ J' a) (hn : PTime code n) (hm : PTime code m)
    (hJ : PTime code J) (hJ' : PTime code J') (ht : PTime code t) (ht' : PTime code t') : RowsLookUniform n J' m t' r :=
  Hybrid.use h (fun a _ x => enlarge (J' a) (t' a - t a) x)
    (room.mono fun _ room _ => ((noisyRows_bind_enlarge room.1 room.2.2).trans (by rw [Nat.add_sub_cancel' room.2.1])).symm)
    (room.mono fun _ room _ => (unif_bind_enlarge (by omega)).symm)

theorem smaller {d l : ℕ} (h : RowsLookUniform (q · ^ l) J (q · ^ d) t r) (side : Sized (fun a => Fin (n a)) l)
    (members : Sized (fun a => Fin (m a)) d) (hJ : PTime code J) : RowsLookUniform n J m t r := by
  obtain ⟨φ, hφ, inj⟩ := side.exists_injective
  obtain ⟨ψ, hψ, inj'⟩ := members.exists_injective
  have hn : PTime code n := .of_listed_fin side.listed
  have hm : PTime code m := .of_listed_fin members.listed
  exact Hybrid.use h (fun a _ x => .pure (fun i => cutDown (φ a) (ψ a) (x.1 i), cutDown (φ a) (ψ a) x.2))
    ((inj.and inj').mono fun _ inj _ => (noisyRows_map_cutDown inj.1 inj.2).symm)
    ((inj.and inj').mono fun _ inj _ => (unif_map_cutDown inj.1 inj.2).symm)

end RowsLookUniform

/-- **Lemma 16.1.** Given the code, noisy sums look uniform as soon as the array has enough rows for an instance of planted
XOR whose strings are a little longer than the dimension of the code. -/
theorem uniform_matrices {d l κ e : ℕ} (h : HasNoisyCode α d l κ e) (admissible : κ + 3 ≤ longest α) {n J m t r : α → ℕ}
    (hn : PTime code n) (hJ : PTime code J) (hm : PTime code m) (ht : PTime code t) (hr : PTime code r)
    (sizes : ∀ᶠ a in large α, n a ≤ q a ^ l ∧ m a ≤ q a ^ d ∧ q a ^ (D * (κ + 3) + 1) ≤ J a ∧ summands (κ + 3) a ≤ t a ∧
      2 * t a ≤ J a ∧ q a ^ (e + 2) ≤ r a) : RowsLookUniform n J m t r := by
  obtain ⟨K, _, _, 𝓛, r₀, hK, hr₀, low, hides⟩ := h
  have first : RowsLookUniform (q · ^ l) (strings (κ + 3)) (q · ^ d) (summands (κ + 3))
      fun a => summands (κ + 3) a * r₀ a + r₀ a :=
    Hybrid.congr (hides.noisySum_alike (hK.mono (κ.le_add_right 2)) (by omega) admissible (by fast) (by fast))
      (fun a _ => (withNoisySum_unif (summands_le_strings _ a)).symm) fun _ _ => rfl
  have second := first.smaller (.fin hn (sizes.mono fun _ h => h.1)) (.fin hm (sizes.mono fun _ h => h.2.1))
    (Setting.ptime_strings _)
  refine (second.more_rows ?_ hn hm (Setting.ptime_strings _) hJ (Setting.ptime_summands _) ht).more_noise ?_ hn hm
    (by ptime) hr
  · filter_upwards [sizes] with a ⟨_, _, rows, weight, half, _⟩
    have := Nat.mul_le_mul (strings_le (κ + 3) a) (two_le_q a)
    rw [pow_succ] at rows
    exact ⟨summands_le_strings _ a, weight, by omega⟩
  · filter_upwards [sizes, low] with a ⟨_, _, _, _, _, rank⟩ low
    have count : summands (κ + 3) a + 1 ≤ q a ^ 2 := by nlinarith [summands_le (κ + 3) a, two_le_q a]
    grw [← add_one_mul, count, low, ← rank, pow_add, mul_comm]

end PlantedXor
