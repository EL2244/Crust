import DecodingToLWE.Attackers.Hybrids
import DecodingToLWE.ShortVectors.Counting
import DecodingToLWE.Translation.RegularVectors

/-! # The planted vector is hard to find

A circuit can check that a candidate x has `w` ones, is zero elsewhere, and satisfies H x = y. Then (x, -1) is a short vector in
the lattice of (H | y), and for uniform y there is none. So finding x would tell the two cases apart. -/

noncomputable section
namespace DecodingToLWE.ShortVectors
open Complexity Cryptography Matrix
variable {𝒜 : Attackers} {q u n w K : ℕ} {r δ : ℝ}

/-- What the circuit checks of an instance (H, y) and a candidate x. It counts the ones modulo `q`. -/
def Solves (w : ℕ) : (Matrix (Fin u) (Fin n) (ZMod q) × (Fin u → ZMod q)) × (Fin n → ZMod q) → Prop
  | ((H, y), x) => (∀ j, x j = 0 ∨ x j = 1) ∧ ∑ j, x j = w ∧ H *ᵥ x = y

theorem Solves.short_vector {H : Matrix (Fin u) (Fin n) (ZMod q)} {y : Fin u → ZMod q} {x : Fin n → ZMod q}
    (h : Solves w ((H, y), x)) (weight : w ≤ n) (large : n < q) (radius : √(w + 1) ≤ r) :
    ∃ z ∈ shortVectors (withColumn H y) r, z ≠ 0 := by
  obtain ⟨binary, ones, rfl⟩ := h
  obtain ⟨T, rfl⟩ : ∃ T : Finset (Fin n), x = fun j => if j ∈ T then 1 else 0 :=
    ⟨Finset.univ.filter (x · = 1), funext fun j => by have := binary j; grind⟩
  have size : T.card = w := CharP.natCast_injOn_Iio (ZMod q) q ((card_finset_fin_le T).trans_lt large) (weight.trans_lt large)
    (by simpa using ones)
  exact short_of_solution H T (by rwa [size])

/-- The check has a small circuit. The number `K` bounds all sizes. -/
theorem decides_solves [NeZero q] (two : 2 ≤ K) (hq : q ≤ K) (hu : u ≤ K) (hn : n ≤ K) :
    Decides (Solves (q := q) (u := u) (n := n) w) (K ^ 20) := by
  have := (UnarySize.zmod q).faithful
  have := (UnarySize.zmod q).len_le.trans hq
  have ring := ringCirc_small q
  let X := (Matrix (Fin u) (Fin n) (ZMod q) × (Fin u → ZMod q)) × (Fin n → ZMod q)
  have entry (j : Fin n) : IsProj fun p : X => p.2 j := (IsProj.apply j).comp IsProj.id.snd
  have equal {Y : Type} [Bits Y] [Faithful Y] [DecidableEq Y] {f g : X → Y} {s} (hf : HasCirc f s) (hg : IsProj g) :
      Decides (fun p => f p = g p) (s + 2 * len Y) :=
    ⟨_, hf.eqTest (hg.hasCirc (s := 0)), fun p => by by_cases e : f p = g p <;> simp [e]⟩
  have notBinary := Decides.any Finset.univ fun j =>
    (Decides.eq_const (entry j) 0).op (fun a b => ¬(a ∨ b)) (.eq_const (entry j) 1)
  have ones := equal (ring.sum Finset.univ fun j => (entry j).hasCirc (s := 0)) (.const (w : ZMod q))
  have product := equal (ring.mulVec (IsProj.id.fst.fst.hasCirc (s := 0)) (IsProj.id.snd.hasCirc (s := 0))) IsProj.id.fst.snd
  obtain ⟨check, circuit, checks⟩ := notBinary.op (fun a b => ¬a ∧ b) (ones.op And product)
  refine ⟨check, circuit.mono (by simp only [len_fun, Finset.card_univ]; poly), fun p => Iff.trans ?_ (checks p)⟩
  exact and_congr_left' (by simp only [Finset.mem_univ, true_and, not_exists_not])

/-- If (H, H x) is pseudorandom, and the lattice of a uniform (H | y) rarely has a vector as short as (x, -1), then x is
hard to find. -/
theorem hard_to_find [NeZero q] (hard : 𝒜.DecisionHard (regularSum q u n w) ((K ^ 20) ^ 30) δ) (pos : 0 < w) (weight : w ≤ n)
    (large : n < q) (radius : √(w + 1) ≤ r) (two : 2 ≤ K) (hq : q ≤ K) (hu : u ≤ K) :
    𝒜.Unpredictable (regularSum q u n w).planted (K ^ 20) (δ + prShort q u (Fin n) r) := by
  have := (UnarySize.zmod q).len_le.trans hq
  have hn := large.le.trans hq
  refine Attackers.Indist.unpredictable hard ((UnarySize.zmod q).array (Fin n)) (decides_solves (w := w) two hq hu hn)
    (fun p drawn => ?complete) ?sound (by poly) (by simp only [len_prod, len_matrix, len_fun]; poly) (by poly) le_rfl
  case complete =>
    obtain ⟨H, -, drawn⟩ := Law.mem_support_bind.1 drawn
    obtain ⟨x, regular, drawn⟩ := Law.mem_support_bind.1 drawn
    obtain rfl : p = ((H, H *ᵥ x), x) := by simpa [regularSum] using drawn
    obtain ⟨T, rfl, rfl⟩ := exists_set_of_regular pos weight regular
    exact ⟨fun j => by by_cases chosen : j ∈ T <;> simp [chosen], by simp, rfl⟩
  case sound => exact Law.pr_mono _ fun (_, _) ⟨_, solves⟩ => Solves.short_vector solves weight large radius

end DecodingToLWE.ShortVectors
