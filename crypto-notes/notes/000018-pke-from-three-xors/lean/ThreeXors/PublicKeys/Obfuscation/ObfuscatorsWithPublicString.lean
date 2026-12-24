import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Compression.RunningTime.PolynomialTimeCompression
import ThreeXors.GeneralTheorem.Parameters.MonotonicityOfHypotheses
import ThreeXors.GeneralTheorem.Parameters.StatementsAtScales
import ThreeXors.Pads.Tree.MonotonicityOfPads
import ThreeXors.PublicKeys.Encryption.EncryptionFromCompression
import ThreeXors.PublicKeys.Encryption.PolynomialTimeOnStrings

/-! # Padding and publishing

Operations on obfuscators with a common random string, as in Lemma 29.2(c). `UPub` says that a family of them runs in
polynomial time, and `Good O S ε η` that all strings but a fraction η give a perfectly correct and (S, ε)-secure
obfuscator.

Such a family can be padded to a common length, and extended from the indices that pass a test to all indices
(`exists_extend`). A part of the index that is drawn at random can be moved into the common random string, and the
probabilities of failure then add up (`exists_draw`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.Schemes
open Pke.Keys Pke.IndependentFactors Unif

/-- An obfuscator that is correct for all coins has error 0. -/
theorem errs_zero_of_always_correct {l s r b : ℕ} {O : Obf l s r b}
    (h : ∀ c ρ x j, O.eval (O.obf (c, ρ), x) j = Notions.Description.run (n := l) (s := s) (m := s) c x j) : O.Errs 0 :=
  fun c x j => (Law.pr_mono (E' := fun _ => False) _ fun ρ ne => ne (h c ρ x j)).trans (by simp [Law.pr])

/-- Security persists for smaller distinguishers and larger advantages. -/
theorem hides_le {l s r b S S' : ℕ} {O : Obf l s r b} {ε ε' : ℝ} (h : O.Hides S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    O.Hides S' ε' :=
  fun c c' same => (h c c' same).mono hS hε

/-- The three bounds in `Good` may be weakened. -/
theorem Good.mono {l s w r b S S' : ℕ} {O : V w → Obf l s r b} {ε ε' η η' : ℝ} (h : Good O S ε η) (hS : S' ≤ S)
    (hε : ε ≤ ε') (hη : η ≤ η') : Good O S' ε' η' :=
  (Law.pr_mono _ fun _ bad good => bad ⟨good.1, hides_le good.2 hS hε⟩).trans (le_trans h hη)

/-- If every string gives a perfectly correct and secure obfuscator, no string is bad. -/
theorem good_of_all {l s w r b S : ℕ} {O : V w → Obf l s r b} {ε : ℝ} (h : ∀ y, (O y).Errs 0 ∧ (O y).Hides S ε) :
    Good O S ε 0 :=
  (Law.pr_mono (E' := fun _ => False) _ fun y bad => bad (h y)).trans (by simp [Law.pr])

/-- A prefix of a uniform string is uniform. -/
theorem law_resize {B r : ℕ} (le : r ≤ B) : law (resize B r) = unif _ :=
  law_of_surjective (resize B r).toAddMonoidHom (Function.LeftInverse.surjective (resize_resize le))

/-- The obfuscator whose common string, coins and output all have `B` bits. It reads prefixes of its inputs and appends
zeros to its output. -/
def padObf {l s w r b : ℕ} (B : ℕ) (O : V w → Obf l s r b) (y : V B) : Obf l s B B :=
  ⟨fun p => resize b B ((O (resize B w y)).obf (p.1, resize B r p.2)),
    fun p => (O (resize B w y)).eval (resize B b p.1, p.2)⟩

/-- Padding changes neither correctness nor security. -/
theorem Good.pad {l s w r b S B : ℕ} {O : V w → Obf l s r b} {ε η : ℝ} (h : Good O S ε η) (le : w + r + b ≤ B) :
    Good (padObf B O) S ε η := by
  unfold Good at h
  rw [← law_resize (show w ≤ B by omega), pr_law] at h
  refine (Law.pr_mono _ fun y bad good => bad ⟨errs_zero_of_always_correct fun c ρ x j => ?_,
    fun c c' same => ?_⟩).trans h
  · show (O (resize B w y)).eval (resize B b (resize b B _), x) j = _
    rw [resize_resize (by omega)]
    exact good.1.eq c _ x j
  · have key (c) : (law fun ρ => (padObf B O y).obf (c, ρ)) =
        (law fun ρ => (O (resize B w y)).obf (c, ρ)).map (resize b B) :=
      law_comp (law_resize (show r ≤ B by omega)) fun ρ => resize b B ((O (resize B w y)).obf (c, ρ))
    rw [key, key]
    exact (good.2 c c' same).map_proj isProj_resize

variable {α : Type} {e : α → Unif.Tree}

/-- A polynomial-time change of the index keeps a family polynomial-time. -/
theorem UPub.pull {α' : Type} {e' : α' → Unif.Tree} {l s w r b : α → ℕ} {O : ∀ a, V (w a) → Obf (l a) (s a) (r a) (b a)}
    (h : UPub e O) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UPub e' fun a => O (φ a) :=
  ⟨h.inputs.pull φ hφ, h.gates.pull φ hφ, h.pub.pull φ hφ, h.coins.pull φ hφ, h.text.pull φ hφ,
    h.obf.pull _ (hφ.ext_map _), h.eval.pull _ (hφ.ext_map _)⟩

/-- Padding keeps a family polynomial-time. -/
theorem UPub.pad {l s w r b B : α → ℕ} {O : ∀ a, V (w a) → Obf (l a) (s a) (r a) (b a)} (h : UPub e O)
    (hB : PTime e B) : UPub e fun a => padObf (B a) (O a) := by
  obtain ⟨hl, hs, hw, hr, hb, obf, eval⟩ := h
  refine ⟨hl, hs, hB, hB, hB, ?_, ?_⟩
  · exact PTime.resize_apply hB.weaken
      (obf.substAlong (f := fun a (q : V (w a) × V (4 * (l a + s a + s a) ^ 2) × V (r a)) => (O a q.1).obf q.2)
        _ ptree_ext ((PTime.resize_apply hw.weaken PTime.var.fst).pair
          (PTime.var.snd.fst.pair (PTime.resize_apply hr.weaken PTime.var.snd.snd))))
  · exact eval.substAlong (f := fun a (q : V (w a) × V (b a) × V (l a)) => (O a q.1).eval q.2)
      _ ptree_ext ((PTime.resize_apply hw.weaken PTime.var.fst).pair
        ((PTime.resize_apply hb.weaken PTime.var.snd.fst).pair PTime.var.snd.snd))

/-- A family defined on the indices that pass a polynomial-time test extends to all indices. At the others it outputs
zero. -/
theorem UPub.exists_extend {Q : α → Prop} (hQ : PDec e Q) {l s : α → ℕ} (hl : PTime e l) (hs : PTime e s)
    {w r b : {a // Q a} → ℕ} {O : ∀ a : {a // Q a}, V (w a) → Obf (l a.1) (s a.1) (r a) (b a)} (h : UPub (sub e Q) O) :
    ExistsUPub e l s fun a _ _ _ O' => ∀ (pass : Q a) S ε η, Good (O ⟨a, pass⟩) S ε η → Good O' S ε η := by
  classical
  -- Pad to a length `B` that is defined at every index.
  obtain ⟨i, hi⟩ := ((h.pub.addNat h.coins).addNat h.text).pbound
  obtain ⟨B, hB, le⟩ := (((PBound.size (e := e)).add (.const 1)).pow i).exists_ptime
  have h' := h.pad (B := fun a => B a.1) hB.restrict
  -- Run the test, and then the padded obfuscator if the index passes.
  refine ⟨B, B, B, fun a y => ⟨fun p => if pass : Q a then (padObf (B a) (O ⟨a, pass⟩) y).obf p else 0,
      fun p => if pass : Q a then (padObf (B a) (O ⟨a, pass⟩) y).eval p else 0⟩,
    ⟨hl, hs, hB, hB, hB, .dite hQ.weaken ?_ (by ptime), .dite hQ.weaken ?_ (by ptime)⟩, fun a pass S ε η good => ?_⟩
  · exact h'.obf.pull
      (fun p : {p : Σ a, V (B a) × V (4 * (l a + s a + s a) ^ 2) × V (B a) // Q p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self
  · exact h'.eval.pull (fun p : {p : Σ a, V (B a) × V (B a) × V (l a) // Q p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self
  · simp only [pass, dite_true]
    exact good.pad ((hi ⟨a, pass⟩).trans (le a))

/-- Suppose that all first parts but a fraction `η'` leave at most a fraction `η` of bad second parts. Then at most a
fraction `η + η'` of the whole strings is bad. -/
theorem good_of_two_part_string {D : Type} [Finite D] [Nonempty D] {l s σ B S : ℕ} (φ : D ≃ V σ)
    {O : D → V B → Obf l s B B} {ε η η' : ℝ} (pos : 0 ≤ η) (h : ((unif D).pr fun y => ¬Good (O y) S ε η) ≤ η') :
    Good (fun y : V (σ + B) => O (φ.symm (left y)) (right y)) S ε (η + η') := by
  unfold Good
  rw [← law_bijective ((φ.prodCongr (.refl (V B))).trans (Fin.appendEquiv σ B)).bijective, pr_law]
  change ((unif (D × V B)).pr fun y =>
    ¬((O (φ.symm (left (Fin.append (φ y.1) y.2))) (right (Fin.append (φ y.1) y.2))).Errs 0 ∧
    (O (φ.symm (left (Fin.append (φ y.1) y.2))) (right (Fin.append (φ y.1) y.2))).Hides S ε)) ≤ _
  simp only [left_append, right_append, Equiv.symm_apply_apply]
  exact (pr_unif_prod _).trans_le (((unif D).ex_le_add_pr pos (fun _ => Law.pr_le_one _ _) fun _ => not_not.1).trans
    (add_le_add_right h η))

variable {D : α → Type} [∀ a, Bits (D a)] [∀ a, Coded (D a)] [∀ a, Coded (Idx (D a))] [∀ a, AddCommGroup (D a)]
  [∀ a, LinearBits (D a)] [∀ a, Finite (D a)]

/-- A common string is split into its two parts in polynomial time. -/
theorem ptree_split_common_string {σ B : α → ℕ} {φ : ∀ a, D a ≃ V (σ a)} (hσ : PTime e σ) (hB : PTime e B)
    (hφ : URenaming e φ) (T : α → Type) [∀ a, Coded (T a)] :
    PTree (ext e fun a => V (σ a + B a) × T a) fun q =>
      ext (ext e D) (fun p => V (B p.1) × T p.1) ⟨⟨q.1, (φ q.1).symm (left q.2.1)⟩, right q.2.1, q.2.2⟩ := by
  have first : PTime (ext e fun a => V (σ a + B a) × T a) fun q => left q.2.1 := by ptime
  have second : PTime (ext e fun a => V (σ a + B a) × T a) fun q => right q.2.1 := by ptime
  have third : PTime (ext e fun a => V (σ a + B a) × T a) fun q => (φ q.1).symm (left q.2.1) := hφ.symm.ptime first
  have fourth : PTime (ext e fun a => V (σ a + B a) × T a) fun q => (right q.2.1, q.2.2) := second.pair PTime.var.snd
  exact PTree.node (PTree.node ptree_ext third) fourth

/-- The obfuscator that reads a part of its index from the common string runs in polynomial time. -/
theorem UPub.draw {l s σ B : α → ℕ} {φ : ∀ a, D a ≃ V (σ a)} (hl : PTime e l) (hs : PTime e s) (hσ : PTime e σ)
    (hB : PTime e B) (hφ : URenaming e φ) {O : ∀ p : Σ a, D a, V (B p.1) → Obf (l p.1) (s p.1) (B p.1) (B p.1)}
    (h : UPub (ext e D) O) :
    UPub e fun a (y : V (σ a + B a)) => O ⟨a, (φ a).symm (left y)⟩ (right y) :=
  ⟨hl, hs, hσ.addNat hB, hB, hB,
    PTime.pull h.obf _ (ptree_split_common_string hσ hB hφ fun a => V (4 * (l a + s a + s a) ^ 2) × V (B a)),
    PTime.pull h.eval _ (ptree_split_common_string hσ hB hφ fun a => V (B a) × V (l a))⟩

/-- **Publishing a random choice.** A part of the index that is uniform in `D` can be read from the common random
string. If it is a bad choice with probability `η'`, the fraction of bad strings grows by `η'`. -/
theorem UPub.exists_draw (hD : PSpace e D) {l s : α → ℕ} (hl : PTime e l) (hs : PTime e s) {w r b : (Σ a, D a) → ℕ}
    {O : ∀ p : Σ a, D a, V (w p) → Obf (l p.1) (s p.1) (r p) (b p)} (h : UPub (ext e D) O) :
    ExistsUPub e l s fun a _ _ _ O' => ∀ S (ε η η' : ℝ), 0 ≤ η →
      ((unif (D a)).pr fun y => ¬Good (O ⟨a, y⟩) S ε η) ≤ η' → Good O' S ε (η + η') := by
  -- Pad to a length `B` that does not depend on the random choice.
  obtain ⟨b₀, hb, le⟩ := ((h.pub.pbound.add h.coins.pbound).add h.text.pbound).exists_forall_le hD.bounded
  obtain ⟨B, hB, le'⟩ := hb.exists_ptime
  obtain ⟨σ, φ, hσ, hφ⟩ := hD.exists_rename
  obtain ⟨O', h', same⟩ : ∃ O' : ∀ p : Σ a, D a, V (B p.1) → Obf (l p.1) (s p.1) (B p.1) (B p.1), UPub (ext e D) O' ∧
      ∀ p S ε η, Good (O p) S ε η → Good (O' p) S ε η :=
    ⟨_, h.pad (B := fun p => B p.1) hB.weaken, fun p S ε η good => good.pad ((le p).trans (le' p.1))⟩
  -- Read the choice from the first `σ` bits of the common string.
  refine ⟨_, _, _, _, h'.draw hl hs hσ hB hφ, fun a S ε η η' pos few => ?_⟩
  have few' : ((unif (D a)).pr fun y => ¬Good (O' ⟨a, y⟩) S ε η) ≤ η' :=
    le_trans (Law.pr_mono _ fun y => mt (same ⟨a, y⟩ S ε η)) few
  exact good_of_two_part_string (l := l a) (s := s a) (B := B a) (S := S) (φ a) (O := fun y => O' ⟨a, y⟩)
    (ε := ε) pos few'

end Pke.Schemes
