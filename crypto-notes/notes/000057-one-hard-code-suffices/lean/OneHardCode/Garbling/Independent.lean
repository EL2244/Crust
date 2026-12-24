import OneHardCode.Garbling.Inputs
import OneHardCode.Garbling.Wires

/-!
# Garbling makes the list independent of its relation

Add a uniform target to the constant coefficient of the cover. The live input wires and the traces then add up to the target.
Without the input, the cover looks uniform, so the target is hidden. With the input, the cover and the target together still look
uniform, so the list looks independent of the whole relation. Hence we may draw the two independently.

This is Lemma 15.10. Because the target is put in directly, the circuit does not need the paper's extra output `τ`.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Cryptography Fintype

variable {P K K' J V : Type} [AddCommGroup P] [Fintype K] [Fintype J] [AddCommGroup V] [Module F2 V] [Finite V]
  {noise : Set V} {uniform : Prop} {t k m a b c c' : ℕ} {ε δ : ℝ}

/-- **An independent pad** (Definition 15.2). A short relation, drawn independently of the list, has a pseudorandom value. -/
structure IndependentPad (noise : Set V) (uniform : Prop) (a c : ℕ) (ε : ℝ) extends ListLaw V uniform a where
  nonempty : Nonempty Entry
  relation : Law ((Entry → F2) × V)
  short : ∀ F ∈ relation.support, Sparse (2 ^ c) F.1 ∧ SumOf noise (2 ^ c) F.2
  hidden : Pseudorandom ε (ideal.prod relation) (fun x => x.1) fun x => codeword x.1 x.2.1 + x.2.2

def IndependentPad.mono {a' : ℕ} (p : IndependentPad noise uniform a c ε) (ha : a ≤ a') (hc : c ≤ c') (hε : ε ≤ δ) :
    IndependentPad noise uniform a' c' δ where
  Entry := p.Entry
  card_le := Exponent.mono p.card_le ha
  ideal := p.ideal
  ideal_eq := p.ideal_eq
  nonempty := p.nonempty
  relation := p.relation
  short F h := (p.short F h).imp (·.mono (Nat.pow_le_pow_right two_pos hc)) (·.mono (Nat.pow_le_pow_right two_pos hc))
  hidden := p.hidden.mono hε

/-- The positions and the noise of a representation can be read off from its values. -/
theorem exists_read_representation (ι : Type) [Fintype ι] (pos : 0 < dim V) :
    ∃ read : ((ι → V) → V) → (ι → F2) × V, Affine read ∧ ∀ e J, (read fun Λ => codeword Λ e + J) = (e, J) := by
  refine ⟨fun F => (fun i => coords V (F (fun j => unit i j • (coords V).symm 1) + F 0) ⟨0, pos⟩, F 0), by affine, fun e J => ?_⟩
  have (i) (v : V) : codeword (fun j => unit i j • v) e = e i • v :=
    (Finset.sum_congr rfl fun _ _ => smul_comm _ _ _).trans (codeword_unit (fun j => e j • v) i)
  simp [this, add_add_cancel_right]

/-- A relation that only looks independent of its list may be made so. -/
theorem IndependentPad.of_looksLike (L : ListLaw V uniform a) (nonempty : Nonempty L.Entry)
    {π : Law (((L.Entry → V) → V) × (L.Entry → V))} (short : ∀ x ∈ π.support, Short noise (2 ^ c) x.1)
    (independent : LooksLike ε π L.ideal) (hidden : (π.map fun x => (x.2, x.1 x.2)) ∼[δ] L.ideal.prod (unif V))
    (pos : 0 < dim V) :
    Nonempty (IndependentPad noise uniform a c (((card L.Entry * dim V * card L.Entry : ℕ) + 1) * (2 * ε) + δ)) := by
  obtain ⟨read, linear, reads⟩ := exists_read_representation L.Entry pos
  replace linear : Affine fun x : ((L.Entry → V) → V) × (L.Entry → V) => read x.1 := (AffineIn.refl _).fst.map linear
  have list := Ands.affine fun x : ((L.Entry → V) → V) × (L.Entry → V) => x.2
  have evaluate := list.pair ((list.map₂ (.affine _ linear.fst) codeword).add (.affine _ linear.snd))
  refine ⟨L, nonempty, π.map fun x => read x.1, fun _ drawn => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 drawn
    obtain ⟨e, J, sparse, small, eq⟩ := (short x hx).exists_sparse
    rw [eq, reads]
    exact ⟨sparse, small⟩
  · refine (((independent.near_prod.symm.map_ands evaluate).congr (by reorder)
      (π.map_congr_support fun x hx => ?_)).trans (hidden.congr rfl (by reorder))).mono (by simp)
    obtain ⟨e, J, -, -, eq⟩ := (short x hx).exists_sparse
    simp only [eq, reads]

namespace WireSystem
variable {f : P → (K' → F2) → V} {view : J → (K → F2) → K' → F2} (W : WireSystem noise uniform f view t a c ε)
  (I : Inputs noise f view t δ)

/-- The relation consists of the live input wires, the traces, and the noise that the programs leave. -/
def relation (b : I.Known) (traces : J → (W.Entry → V) → V) : (W.Entry → V) → V :=
  codeword (fun B Λ => Λ (W.input B)) (monomials (I.key b)) + ∑ j, traces j + fun _ => I.error b

/-- The relation and the list, when a uniform target is added to the cover. -/
def experiment : Law (((W.Entry → V) → V) × (W.Entry → V)) :=
  I.known.bind fun b => ((I.data b).bind fun z => law fun target : V => (z.1, z.2 + constant target)).bind fun z =>
    W.coins.map fun ω => (W.relation I b fun j => W.trace ω j (z.1 j) (view j (I.key b)), W.list ω z)

theorem short_relation : ∀ x ∈ (W.experiment I).support, Short noise (card (Monomial K t) * 1 + card J * 2 ^ c + card J) x.1 := by
  intro _ drawn
  obtain ⟨b, hb, second⟩ := Law.mem_support_bind.1 drawn
  obtain ⟨z, -, third⟩ := Law.mem_support_bind.1 second
  obtain ⟨ω, hω, rfl⟩ := Law.mem_support_map.1 third
  have wires : Short noise _ _ := SumOf.sum_univ fun B => SumOf.smul (short_entry (W.input B)) (monomials (I.key b) B)
  exact (wires.add (.sum_univ fun j => W.short ω hω j (z.1 j) (view j (I.key b)))).add
    ((I.small b hb).map (fun J _ => J) (fun _ _ => rfl) fun J hJ => .inr ⟨J, hJ, rfl⟩)

/-- With the input: the list looks fresh, given the relation. -/
theorem list_looks_independent : LooksLike (2 ^ a * (δ + ε)) (W.experiment I) W.ideal :=
  .bind _ fun b => (W.secure (view · (I.key b)) (I.with_key b)).given (W.relation I b) (by unfold relation; affine)

/-- Without the input: the value of the relation is the target, and the list hides it. -/
theorem value_looks_uniform : ((W.experiment I).map fun x => (x.2, x.1 x.2)) ∼[2 ^ a * (δ + ε)] W.ideal.prod (unif V) := by
  have hidden := Near.bind (unif V) fun target _ => (W.secure 0
    ((I.without_key.map (fun p => p) (· + constant target)).congr rfl (law_add_right _))).near_snd.map fun Λ => (Λ, target)
  refine hidden.congr (Eq.trans (b := I.known.bind fun b => (I.data b).bind fun z => (unif V).bind fun target =>
    W.coins.map fun ω => (W.list ω (z.1, z.2 + constant target), target)) (by reorder) ?_) (Law.bind_comm _ _ _)
  unfold experiment
  nest
  refine I.known.bind_congr fun b => (I.data b).bind_congr_support fun z hz => (unif V).bind_congr fun target =>
    W.coins.map_congr fun ω => Prod.ext rfl ?_
  simp only [relation, Pi.add_apply, codeword_at, Finset.sum_apply]
  rw [W.correct ω (z.1, z.2 + constant target), codeword_add_left, codeword_constant, ← I.cancels b z hz]
  cancel_pairs

end WireSystem

/-- **The garbling lemma** (Lemma 15.10). A sharing with few shares gives an independent pad. A uniform list stays uniform. -/
theorem Sharing.independentPad [Nonempty K] (S : Sharing noise uniform (t + 2) a c ε)
    (pads : ∀ (Name : Type) [Fintype Name], card Name ≤ 2 ^ c → Sealed noise Name k a c ε) (hint : HidesSelectedLabels K k c ε)
    (bits : 1 + (t + card K) ≤ 2 ^ m) (few : (m + 2) * (t + 2) ≤ c) (ht : 0 < t) (pos : 0 < dim V) (size : dim V ≤ 2 ^ b)
    (large : 100 ≤ c) (le : c ≤ a) : Nonempty (IndependentPad noise uniform (64 * a) (64 * c) (2 ^ (300 * a + b) * ε)) := by
  have nonneg := S.nonneg
  -- All monomials that occur are few.
  have count (X : Type) [Fintype X] (h : card X ≤ 2 ^ m) (d) (hd : t ≤ d ∧ d ≤ t + 2) : card (Monomial X d) ≤ 2 ^ c :=
    Exponent.mono (card_monomial_le (h.trans (Nat.le_mul_of_pos_right _ (by omega)))) ((Nat.mul_le_mul_left _ hd.2).trans few)
  have names := count K (by omega) t (by omega)
  have inputs := count K (by omega) (t + 1) (by omega)
  have : 2 ^ m ≤ 2 ^ c := Nat.pow_le_pow_right two_pos (by linarith [Nat.zero_le (m * t)])
  have hK : card K ≤ 2 ^ c := by omega
  have copies : card ((K × F2) × Monomial K t) ≤ 2 ^ (3 * c) := by simp only [card_prod, ZMod.card]; count_bits
  -- Cover the inputs, garble the programs that cancel the cover, and draw the relation afresh.
  obtain ⟨P, _, f, computes, ⟨I⟩⟩ :=
    exists_inputs (a := a) ((pads _ names).mono (by omega) (by omega) le_rfl) hint hK (by omega) large le
  obtain ⟨W⟩ := (S.mono (by omega) (by omega) le_rfl).wireSystem computes guardedView_affine (by count_bits) (by count_bits)
    (Exponent.mono (count _ (by simpa using bits) _ (by omega)) (by omega)) (by omega) (by omega)
  obtain ⟨pad⟩ := IndependentPad.of_looksLike (c := 64 * c) W.toListLaw ⟨W.input .one⟩
    (fun x drawn => (W.short_relation I x drawn).mono (by count_bits)) (W.list_looks_independent I) (W.value_looks_uniform I) pos
  have entries := W.card_le
  exact ⟨pad.mono (by omega) le_rfl (by count_bits)⟩

end OneHardCode.Planting
