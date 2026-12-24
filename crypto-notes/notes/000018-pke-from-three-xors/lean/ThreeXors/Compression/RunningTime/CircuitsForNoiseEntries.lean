import ThreeXors.Compression.NoiseSystem.NoiseFromBitStrings
import ThreeXors.Compression.RunningTime.ComputedNoiseIndices
import ThreeXors.ThinTables.RunningTime.SamplersFromWindowLists

/-! # Writing the circuits of the noise

The sampler of `NoiseFromBitStrings`, with the running time claimed in Proposition 13.16. If the windows of the spaces
are listed in polynomial time, then the circuit for each entry of the noise is written in polynomial time. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Unif BiasedNoise Chart

variable {α : Type} {e : α → Unif.Tree} {X : α → Type} {G : Type} [Fintype G] [Coded G] {A B : ∀ a, Chart (X a) G}
  [∀ a, Coded (A a).Plane] [∀ a, Coded (B a).Plane]

section Circuits
variable {Y : α → Type} [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] {T : ∀ a, Y a → Tables (A a) (B a)}
  {x : ∀ a, X a → F2} {s : α → ℕ}

omit [Fintype G] in
/-- The circuit of `hasCirc_pairs`, for one entry of the sum of the noise products, is written in polynomial time. -/
private theorem uCirc_pairs (hA : UChart e A)
    (h : UCirc (ext e fun a => Draw (A a) (B a)) (fun q y => T q.1 y q.2 (x q.1)) fun q => s q.1)
    {p : ∀ a, Y a → (A a).Lane → Table (X a)}
    (hp : UCirc (ext e fun a => (A a).Lane) (fun q y => p q.1 y q.2 (x q.1)) fun q => s q.1) :
    UCirc e (fun a y => pairs ((T a y).lane (p a y)) (x a)) fun a => Fintype.card (A a).Plane * (14 * s a + 16) := by
  obtain ⟨planes, frame, helper⟩ := hA
  -- Look up the circuits for the mask, the tables of the frames and the cofactors of each noise factor.
  have base : UCirc (ext e fun a => (A a).Lane) (fun q y => (T q.1 y).t q.2 (x q.1)) fun q => s q.1 :=
    h⟪fun q => ⟨q.1, .inr (.inl q.2)⟩⟫
  have main : UCirc (ext e fun a => (A a).Lane) (fun q y => (T q.1 y).m ((A q.1).frame q.2) (x q.1)) fun q => s q.1 :=
    h⟪fun q => ⟨q.1, .inl ((A q.1).frame q.2)⟩⟫
  have help : UCirc (ext (ext e fun a => (A a).Lane) fun _ => Bool)
      (fun q y => (T q.1.1 y).m ((A q.1.1).helper q.1.2 q.2) (x q.1.1)) fun q => s q.1.1 :=
    h⟪fun q => ⟨q.1.1, .inl ((A q.1.1).helper q.1.2 q.2)⟩⟫
  have cof : UCirc (ext (ext e fun a => (A a).Lane) fun _ => Bool)
      (fun q y => (T q.1.1 y).q q.1.2 q.2 (x q.1.1)) fun q => s q.1.1 :=
    h⟪fun q => ⟨q.1.1, .inr (.inr (.inl (q.1.2, q.2)))⟩⟫
  -- Join them to a circuit for the factor.
  have lane : UCirc (ext e fun a => (A a).Lane) (fun q y => (T q.1 y).lane (p q.1 y) q.2 (x q.1))
      fun q => 7 * s q.1 + 7 := by
    have offset := UCirc.sum_univ (s := fun q : Σ a, (A a).Lane => s q.1 + s q.1 + 1) (f := fun q c y =>
      (T q.1 y).m ((A q.1).helper q.2 c) (x q.1) * (T q.1 y).q q.2 c (x q.1)) (.const _) (.const _) (help.mul cof)
    refine (((base.add (.const _) offset).add (.const _) (main.mul hp)).congr fun q y => ?_).mono fun q => ?_
    · simp only [Tables.lane, Tables.offset, Finset.sum_apply, Pi.add_apply, Pi.mul_apply]
    · simp only [Fintype.card_bool, len_F2]
      omega
  -- Multiply the two factors of each noise product, and add up.
  have side (c : Bool) : UCirc (ext e fun a => (A a).Plane) (fun q y => (T q.1 y).lane (p q.1 y) (q.2, c) (x q.1))
      fun q => 7 * s q.1 + 7 := lane⟪fun q => ⟨q.1, (q.2, c)⟩⟫
  refine ((UCirc.sum_univ (s := fun a => 7 * s a + 7 + (7 * s a + 7) + 1) (f := fun a π y =>
    (T a y).lane (p a y) (π, false) (x a) * (T a y).lane (p a y) (π, true) (x a)) (.const _) planes
    ((side false).mul (side true))).congr fun a y => ?_).mono fun a => Nat.mul_le_mul_left _ ?_
  · simp only [pairs, Finset.sum_apply, Pi.mul_apply]
  · rw [len_F2]
    omega

/-- The circuit of `hasCirc_E`, for one entry of the noise, is written in polynomial time from circuits for the entries
of its tables. -/
theorem uCirc_E (hA : UChart e A) (hB : UChart e B) {T' : ∀ a, Y a → Tables (B a) (A a)}
    (h : UCirc (ext e fun a => Draw (A a) (B a)) (fun q y => T q.1 y q.2 (x q.1)) fun q => s q.1)
    (h' : UCirc (ext e fun a => Draw (B a) (A a)) (fun q y => T' q.1 y q.2 (x q.1)) fun q => s q.1) :
    UCirc e (fun a y => E (T a y) (T' a y) (x a))
      fun a => (Fintype.card G + Fintype.card (A a).Plane + Fintype.card (B a).Plane) * (14 * s a + 16) + 2 := by
  have frames : UCirc (ext e fun _ => G) (fun q y => (T q.1 y).m q.2 (x q.1) * (T' q.1 y).m q.2 (x q.1))
      fun q => s q.1 + s q.1 + 1 :=
    .mul h⟪fun q => ⟨q.1, .inl q.2⟩⟫ h'⟪fun q => ⟨q.1, .inl q.2⟩⟫
  have := ((UCirc.sum_univ (s := fun a => s a + s a + 1) (f := fun a g y => (T a y).m g (x a) * (T' a y).m g (x a))
    (.const _) (.const _) frames).add (.const _)
    (uCirc_pairs hA h (p := fun a y => (T' a y).w) h'⟪fun q => ⟨q.1, .inr (.inr (.inr q.2))⟩⟫)).add (.const _)
    (uCirc_pairs hB h' (p := fun a y => (T a y).w) h⟪fun q => ⟨q.1, .inr (.inr (.inr q.2))⟩⟫)
  refine (this.congr fun a y => ?_).mono fun a => ?_
  · simp only [E_eq, Finset.sum_apply, Pi.add_apply, Pi.mul_apply]
  · have := Nat.mul_le_mul_left (Fintype.card G) (show s a + s a + 1 + 1 ≤ 14 * s a + 16 by omega)
    rw [len_F2, add_mul, add_mul]
    omega

end Circuits

variable [∀ a, Fintype (X a)] [∀ a, Coded (X a)] {g₀ : G} {c d k p : α → ℕ}

/-- `exists_noise_sampler` for computed lists of windows: the number of random bits is computed, and the circuits for
the entries are written, in polynomial time. -/
theorem exists_ptime_noise_sampler (hX : Listed e X) (points : PBound e fun a => 2 ^ Fintype.card (X a))
    (uA : UChart e A) (uB : UChart e B) (hA : ∀ a, (A a).Pointed g₀) (hB : ∀ a, (B a).Pointed g₀)
    (wA : USpanned (ext e fun a => Draw (A a) (B a)) (fun q => (A q.1).space (B q.1) q.2) (fun q => c q.1)
      fun q W => d q.1 ≤ W.card)
    (wB : USpanned (ext e fun a => Draw (B a) (A a)) (fun q => (B q.1).space (A q.1) q.2) (fun q => c q.1)
      fun q W => d q.1 ≤ W.card)
    (hp : ∀ a, Fintype.card G + Fintype.card (A a).Plane + Fintype.card (B a).Plane ≤ p a) (hk : ∀ a, p a ≤ 2 ^ k a) :
    ∃ (r : α → ℕ) (val : ∀ a, (X a → F2) → V (r a) → F2 → F2), PTime e r ∧
      UCirc (ext e fun a => X a → F2) (fun q (z : V (r q.1) × F2) => val q.1 q.2 z.1 z.2)
        (fun q => 2 ^ (c q.1 + k q.1 + 6)) ∧
      ∀ a, r a * 2 ^ d a ≤ 2 ^ (c a + k a + 4 + Fintype.card (X a)) ∧ SamplesNoise (A a) (B a) g₀ (p a) (val a) := by
  classical
  have planesA := uA.planes
  have planesB := uB.planes
  -- Sample all the given and hidden tables from one string.
  let S (a) := Sum.elim ((A a).space (B a)) ((B a).space (A a))
  obtain ⟨r, η, hr, circ, spec⟩ := USpanned.exists_sampler_pi (S := S) (c := c) (d := d)
    (.sumCases (S := S) (P := fun a W => d a ≤ W.card) wA wB) (by ptime) hX points
  refine ⟨r, fun a x ξ b => block (A a) (B a) g₀ (fun _ => b) (fun j => η a ξ (.inl j), fun j => η a ξ (.inr j)) x, hr,
    ?_, fun a => ⟨(spec a).1.trans (noise_bits_le ((hp a).trans (hk a)) _),
      samplesNoise_of_uniform (hA a) (hB a) (hp a) (spec a).2⟩⟩
  -- The sampler comes with a circuit for each entry of each table.
  have left : UCirc (ext (ext e fun a => X a → F2) fun q => Draw (A q.1) (B q.1))
      (fun q ξ => (η q.1.1 ξ (.inl q.2) : Table _) q.1.2) fun q => 2 ^ c q.1.1 :=
    circ⟪fun q => ⟨q.1.1, (.inl q.2, q.1.2)⟩⟫
  have right : UCirc (ext (ext e fun a => X a → F2) fun q => Draw (B q.1) (A q.1))
      (fun q ξ => (η q.1.1 ξ (.inr q.2) : Table _) q.1.2) fun q => 2 ^ c q.1.1 :=
    circ⟪fun q => ⟨q.1.1, (.inr q.2, q.1.2)⟩⟫
  -- At the frame `g₀`, read the entry of the argument instead.
  have framed : UCirc (ext (ext e fun a => X a → F2) fun q => Draw (A q.1) (B q.1))
      (fun q (z : V (r q.1.1) × F2) => (Coins.val fun j => η q.1.1 z.1 (.inl j)).withFrame g₀ (fun _ => z.2) q.2 q.1.2)
      fun q => 2 ^ c q.1.1 := by
    refine (UCirc.pdecIte (c := fun q : Σ q : Σ a, X a → F2, Draw (A q.1) (B q.1) => q.2 = .inl g₀)
      (.eq .var (PTime.const g₀).inl) UProj.id.snd.uCirc (left.comp_proj UProj.id.fst)).congr fun q z => ?_
    by_cases hj : q.2 = .inl g₀ <;> simp only [hj, Tables.withFrame, Function.update_apply, ite_true, ite_false]
    rfl
  -- Put these circuits into that of the polynomial.
  exact (uCirc_E (x := fun q : Σ a, X a → F2 => q.2) (s := fun q => 2 ^ c q.1)
    (T := fun q (z : V (r q.1) × F2) => (Coins.val fun j => η q.1 z.1 (.inl j)).withFrame g₀ fun _ => z.2)
    (T' := fun q z => Coins.val fun j => η q.1 z.1 (.inr j)) (uA.pull _ ptree_ext) (uB.pull _ ptree_ext) framed
    (right.comp_proj UProj.id.fst)).mono fun q => noise_entry_size_le ((hp _).trans (hk _))

end Pke.IndependentFactors
