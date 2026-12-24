import OilAndVinegar.Background.Pseudorandom

/-!
# Keys and ciphertexts as strings

A scheme whose keys and ciphertexts are matrices becomes a scheme on strings when the entries are put in a row. If it is
correct only from some size on, the security parameter is shifted past that size. (The paper instead sends the bit
unencrypted at the small sizes.)
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter

variable {F : Type} [Field F] [Fintype F] [Coded F] {PK SK C : ℕ → Type} [∀ n, Coded (PK n)] [∀ n, Coded (SK n)]
  [∀ n, Coded (C n)] {E : ∀ n, Encryption (PK n) (SK n) F2 (C n)}

/-- Uniformity, in the calculus of polynomial time. -/
theorem isUniform_iff : IsUniform F E ↔ PDraw enc (fun n => (E n).gen) F ∧
    PDraw (ext enc fun n => PK n × F2) (fun p => (E p.1).enc p.2.1 p.2.2) F ∧
      PTime (ext enc fun n => SK n × C n) fun p => (E p.1).dec p.2.1 p.2.2 :=
  ⟨fun h => ⟨samplableOver_iff.1 h.gen, samplableOver_iff.1 h.enc, efficient_iff.1 h.dec⟩,
    fun ⟨gen, enc, dec⟩ => ⟨samplableOver_iff.2 gen, samplableOver_iff.2 enc, efficient_iff.2 dec⟩⟩

theorem IsUniform.comp (h : IsUniform F E) {k : ℕ → ℕ} (hk : PTime Coded.enc k) : IsUniform F fun n => E (k n) :=
  let ⟨gen, enc, dec⟩ := isUniform_iff.1 h
  isUniform_iff.2 ⟨gen.pull k hk, enc.pull _ (PTree.ext_map hk fun n => PK n × F2),
    dec.pull _ (PTree.ext_map hk fun n => SK n × C n)⟩

variable [Bits F] [Faithful F] [∀ n, Bits (PK n)] [∀ n, Bits (C n)] [∀ n, Coded (Idx (PK n))] [∀ n, Coded (Idx (C n))]
  [∀ n, Finite (PK n)] [∀ n, Nonempty (PK n)] [∀ n, Finite (C n)] [∀ n, Nonempty (C n)]

theorem PseudorandomEncryptionExists.of_correct_scheme (uniform : IsUniform F E) (correct : ∀ n, PerfectlyCorrect (E n))
    (secure : ∀ b, LooksRandom fun n => (E n).view fun _ => b) (hPK : PStrings enc PK F) (hSK : PStrings enc SK F)
    (hC : PStrings enc C F) (bits : PSpace enc fun n => PK n × C n) : PseudorandomEncryptionExists F := by
  obtain ⟨_, _, _⟩ := isUniform_iff.1 uniform
  obtain ⟨p, writeKey, readKey, read_writeKey, write_readKey, _, _, _⟩ := hPK
  obtain ⟨s, writeSecret, readSecret, read_writeSecret, -, -, _, _⟩ := hSK
  obtain ⟨c, writeText, readText, read_writeText, write_readText, _, _, _⟩ := hC
  refine ⟨p, s, c, fun n =>
    { gen := (E n).gen.map fun keys => (writeKey n keys.1, writeSecret n keys.2)
      enc := fun key b => ((E n).enc (readKey n key) b).map (writeText n)
      dec := fun secret text => (E n).dec (readSecret n secret) (readText n text) }, ?_, fun n => ?_, fun b => ?_⟩
  · exact isUniform_iff.2 ⟨by ptime, by ptime, by ptime⟩
  · simp only [PerfectlyCorrect, Law.mem_support_map]
    rintro _ ⟨keys, possible, rfl⟩ b _ ⟨text, encrypts, rfl⟩
    rw [read_writeKey] at encrypts
    rw [read_writeSecret, read_writeText, correct n keys possible b text encrypts]
  · refine (secure b).reduction (fun _ => .pure ()) (fun n view _ => (writeKey n view.1, writeText n view.2)) (by ptime)
      (fun n => ?_) (fun n => ?_) (hX := bits)
    · simp only [Encryption.view, Law.map_bind, read_writeKey]
      rfl
    · exact law_eq_unif_of_inverse (fun view => (readKey n view.1, readText n view.2))
        (by simp [read_writeKey, read_writeText]) (by simp [write_readKey, write_readText])

/-- A scheme on any types that consist of field elements gives the conclusion of Theorem 1.1. -/
theorem PseudorandomEncryptionExists.of_scheme (uniform : IsUniform F E) (correct : ∀ᶠ n in atTop, PerfectlyCorrect (E n))
    (secure : ∀ b, LooksRandom fun n => (E n).view fun _ => b) (hPK : PStrings enc PK F := by polytime)
    (hSK : PStrings enc SK F := by polytime) (hC : PStrings enc C F := by polytime)
    (bits : PSpace enc fun n => PK n × C n := by polytime) : PseudorandomEncryptionExists F := by
  obtain ⟨start, correct⟩ := eventually_atTop.1 correct
  have shift : PTime enc fun n => n + start := by ptime
  exact .of_correct_scheme (uniform.comp shift) (fun n => correct _ (by omega))
    (fun b => Indistinguishable.comp (secure b) (· + start) (c := 1) (.of_forall fun n => by simp))
    (hPK.pull _ shift) (hSK.pull _ shift) (hC.pull _ shift) (bits.pull _ shift)

end OilAndVinegar
