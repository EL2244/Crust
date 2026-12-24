import ThreeXors.Paper.General.PadStatements
import ThreeXors.Paper.General.Translation.Probability

/-! # Pseudorandom maps in the form that the proof uses

The working definitions number the keys, write the values as strings, and have rational advantages. A real bound ε
loses nothing when it is replaced by a close enough rational one, since there are finitely many distinguishers and each
has a rational advantage. -/

namespace ThreeXors.Paper
open Filter Complexity Cryptography Pke.GeneralProof

/-- The rational numbers up to ε. The filter `atTop` on them approaches ε from below. -/
abbrev RationalBelow (ε : ℝ) : Type := {q : ℚ // q ≤ ε}

instance (ε : ℝ) : Nonempty (RationalBelow ε) :=
  let ⟨q, lt⟩ := exists_rat_lt ε
  ⟨q, lt.le⟩

theorem exists_rat_pr {Ω X : Type} [_root_.Finite Ω] [Nonempty Ω] (G : Ω → X) (E : X → Prop) :
    ∃ q : ℚ, (law G).pr E = q :=
  ⟨_, ((enum_all_true.prob fun ω => E (G ω)).trans (pr_unif_eq _)).symm⟩

variable {X ι : Type} [Complexity.Bits X] [_root_.Finite X] [Nonempty X] [_root_.Finite ι] {A : Set X} {S : ℕ}

theorem PseudorandomWithin.eventually_rational {ε : ℝ} (h : PseudorandomWithin A S ε) :
    ∀ᶠ q : RationalBelow ε in atTop, PseudorandomWithin A S q.val := by
  obtain ⟨Key, _, _, G, within, secure⟩ := h
  suffices ∀ᶠ q : RationalBelow ε in atTop, Pseudorandom (law G) S q.val from
    this.mono fun _ secure => ⟨Key, ‹_›, ‹_›, G, within, secure⟩
  refine eventually_all.2 fun D => eventually_imp_distrib_left.2 fun small => ?_
  obtain ⟨p, real⟩ := exists_rat_pr G (D · = 1)
  obtain ⟨p', ideal⟩ := exists_rat_pr (fun x : X => x) (D · = 1)
  have advantage := secure D small
  rw [law_id] at ideal
  rw [real, ideal] at advantage ⊢
  exact (eventually_ge_atTop ⟨|p - p'|, mod_cast advantage⟩).mono fun q (le : |p - p'| ≤ q.val) => mod_cast le

/-- Number the keys, and write each value as a string. -/
theorem PseudorandomWithin.on_strings {ε : ℚ} (h : PseudorandomWithin A S ε) (write : X ≃ (ι → F2))
    (proj : IsProj write) : ∃ (r : ℕ) (G : Fin (r + 1) → X),
      (∀ k, G k ∈ A) ∧ Generic.Pseudorandom (ι := ι) (fun k => write (G k)) S ε := by
  obtain ⟨Key, _, _, G, within, secure⟩ := h
  obtain ⟨r, ⟨key⟩⟩ := exists_fin_equiv Key
  refine ⟨r, fun k => G (key k), fun _ => within _,
    (indist_iff_lists (enum_finRange _) (enum_all_true (α := ι → F2)) (fun k => write (G (key k))) id ε).1 ?_⟩
  rw [law_comp (law_bijective key.bijective) fun k => write (G k), law_bijective Function.bijective_id,
    ← law_bijective write.bijective]
  exact fun _ small => secure _ (small.comp_proj proj)

/-- An array of tables as one string. -/
def arrayString (v n : ℕ) : (Str v → Str v → Table n) ≃ (Str v × Str v × Str n → F2) where
  toFun F q := F q.1 q.2.1 q.2.2
  invFun y α β x := y (α, β, x)

/-- A matrix as one string. -/
def matrixString (n : ℕ) : TallMatrix n ≃ (Str n × Str n × Str n → F2) := (Equiv.curry ..).trans (arrayString n n)

theorem isProj_arrayString {v n : ℕ} : IsProj (arrayString v n) :=
  fun ⟨q, _⟩ => .inl ⟨⟨q.1, q.2.1, q.2.2, ()⟩, rfl⟩

theorem isProj_matrixString {n : ℕ} : IsProj (matrixString n) :=
  fun ⟨q, _⟩ => .inl ⟨⟨(q.1, q.2.1), q.2.2, ()⟩, rfl⟩

end ThreeXors.Paper
