import SatTimeSpace.Encodings.LocalEncoding
import SatTimeSpace.Background.PolynomialTime.Decoding
/-!
# Strings whose bits are computed on demand

The text of a formula is put together from a few short words and many blocks of one length, each of
which depends on one clause. Any bit of such a text is found by a division with remainder.
-/
namespace SatTimeSpace

/-- The string `text p F` is made from a pair of formulas `F`, and from a parameter `p` that consists
of a code and λ. Its length is at most 2^λ poly(|p|) and does not depend on `F`. The length, and each
bit from one clause, are computed in time poly(|p|). -/
def LocalText (text : Tree × Unary → (Bool → ℕ → Clause) → List Bool) : Prop :=
  ∃ (len factor : Tree × Unary → ℕ) (ask : Tree × Unary → ℕ → Bool × ℕ)
    (read : Tree × Unary → ℕ → Clause → Bool),
    PolyTime len ∧ Small factor ∧ PolyTime2 ask ∧ PolyTime3 read ∧
    (∀ p, len p ≤ 2 ^ p.2.val * factor p) ∧ (∀ p F, (text p F).length = len p) ∧
    ∀ p F j, (text p F).getD j false = read p j (Function.uncurry F (ask p j))

/-! ## Blocks of one length -/

section
variable {f : ℕ → List Bool} {L : ℕ}

theorem length_blocks (h : ∀ k, (f k).length = L) (N : ℕ) :
    ((List.range N).flatMap f).length = N * L := by
  simp [h, List.map_const']

theorem getD_append_ite (l m : List Bool) (j : ℕ) : (l ++ m).getD j false =
    if j < l.length then l.getD j false else m.getD (j - l.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

theorem getD_blocks (h : ∀ k, (f k).length = L) (N j : ℕ) :
    ((List.range N).flatMap f).getD j false =
      if j < N * L then (f (j / L)).getD (j % L) false else false := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, getD_append_ite, ih,
      length_blocks h, Nat.succ_mul]
    by_cases earlier : j < N * L
    · rw [ite_eq_left earlier, ite_eq_left earlier, ite_eq_left (by omega)]
    rw [ite_eq_right earlier]
    split
    · have last : j / L = N := Nat.div_eq_of_lt_le (by omega) (by rwa [Nat.succ_mul])
      rw [Nat.mod_def, last, Nat.mul_comm]
    · exact List.getD_eq_default _ _ (by rw [h]; omega)

end

/-! ## Putting a text together -/

namespace LocalText
variable {text text' : Tree × Unary → (Bool → ℕ → Clause) → List Bool}

theorem congr (h : LocalText text) (same : ∀ p F, text' p F = text p F) : LocalText text' := by
  rwa [show text' = text from funext₂ same]

/-- A short word that does not depend on the formulas. -/
theorem word (w : Tree × Unary → List Bool) (hw : PolyTime w) : LocalText fun p _ => w p :=
  ⟨fun p => (w p).length, fun p => (w p).length, fun _ _ => (true, 0),
    fun p j _ => (w p).getD j false, by pt, by pt, by pt, by pt,
    fun _ => Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _), fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem append (first : LocalText text) (second : LocalText text') :
    LocalText fun p F => text p F ++ text' p F := by
  obtain ⟨len, factor, ask, read, _, _, _, _, bound, length, bits⟩ := first
  obtain ⟨len', factor', ask', read', _, _, _, _, bound', length', bits'⟩ := second
  refine ⟨fun p => len p + len' p, fun p => factor p + factor' p,
    fun p j => if j < len p then ask p j else ask' p (j - len p),
    fun p j c => if j < len p then read p j c else read' p (j - len p) c,
    by pt, by pt, by pt, by pt, fun p => ?_, fun p F => ?_, fun p F j => ?_⟩
  · exact (Nat.add_le_add (bound p) (bound' p)).trans_eq (Nat.mul_add ..).symm
  · simp only [List.length_append, length, length']
  · simp only [getD_append_ite, length, bits, bits']
    split <;> rfl

theorem drop (h : LocalText text) (n : Tree × Unary → ℕ) (hn : PolyTime n) :
    LocalText fun p F => (text p F).drop (n p) := by
  obtain ⟨len, factor, ask, read, _, _, _, _, bound, length, bits⟩ := h
  refine ⟨fun p => len p - n p, factor, fun p j => ask p (n p + j), fun p j c => read p (n p + j) c,
    by pt, by pt, by pt, by pt, fun p => (Nat.sub_le _ _).trans (bound p), fun p F => ?_,
    fun p F j => Eq.trans ?_ (bits p F (n p + j))⟩
  · simp only [List.length_drop, length]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Quasi-linearly many blocks of one length. Block `k` depends on the clause `which p k`. -/
theorem blocks (N factor : Tree × Unary → ℕ) (which : Tree × Unary → ℕ → Bool × ℕ)
    (block : Tree × Unary → ℕ → Clause → List Bool) (hN : PolyTime N) (hfactor : Small factor)
    (hwhich : PolyTime2 which) (hblock : PolyTime3 block) (few : ∀ p, N p ≤ 2 ^ p.2.val * factor p)
    (equal : ∀ p k c, (block p k c).length = (block p 0 default).length) :
    LocalText fun p F =>
      (List.range (N p)).flatMap fun k => block p k (Function.uncurry F (which p k)) := by
  obtain ⟨L, hL, equal⟩ : ∃ L : Tree × Unary → ℕ, Small L ∧ ∀ p k c, (block p k c).length = L p :=
    ⟨fun p => (block p 0 default).length, by pt, equal⟩
  exact ⟨fun p => N p * L p, fun p => factor p * L p, fun p j => which p (j / L p),
    fun p j c => if j < N p * L p then (block p (j / L p) c).getD (j % L p) false else false,
    by pt, by pt, by pt, by pt,
    fun p => (Nat.mul_le_mul_right _ (few p)).trans_eq (Nat.mul_assoc ..),
    fun p F => length_blocks (fun k => equal p k _) _,
    fun p F j => getD_blocks (fun k => equal p k (Function.uncurry F (which p k))) _ j⟩

/-- Such a text is a local reduction to a family of problems if, for each of them, some code makes
it an instance with the right answer. -/
noncomputable def encoding {ι : Type} {A : ι → Problem} (h : LocalText text)
    (long : ∀ p F, p.2.val ≤ (text p F).length)
    (correct : ∀ i, ∃ t, ∀ la F b, PairInstance la F b → A i (text (t, ⟨la⟩) F) b) :
    LocalEncoding A := Classical.choice <| by
  obtain ⟨len, factor, ask, read, len_pt, small, ask_pt, read_pt, bound, length, bits⟩ := h
  choose code correct using correct
  refine ⟨{
    code, len, ask, read, len_pt, ask_pt, read_pt
    text := fun i la => text (code i, ⟨la⟩)
    le_len := fun i la => (long (code i, ⟨la⟩) default).trans_eq (length _ _)
    len_le := fun i => ?_
    correct := correct
    length_text := fun _ _ _ _ _ => length _ _
    read_text := fun _ _ _ _ _ => bits _ _ }⟩
  obtain ⟨K, polynomial⟩ : Poly fun la : Unary => factor (code i, la) := Small.poly (by pt)
  exact ⟨K, fun la => (bound _).trans (Nat.mul_le_mul_left _ (polynomial ⟨la⟩))⟩

end LocalText
end SatTimeSpace
