import CipherToDecoding.Lock.Defs
import CipherToDecoding.Lock.Key
import CipherToDecoding.Lock.Reading
import CipherToDecoding.Reduction.Steps

/-!
# Encryption under the bits of the key

Section 12, and the start of Step 4 of Proposition 13.1. For each position and each bit, the vectors that belong there
are encrypted under a fresh key of the cipher at a short block length. These keys are the table of Lemma 12.1, which is
applied to known pairs of the key under attack, at a longer block length.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Filter Shared

namespace Lock

section Affine
variable (E : Cipher) {M Copy : Type} [Fintype M] [Fintype Copy]

theorem affine_in_table (ω : E.Instance) (P : Slot M Copy → Block E.n) : IsAffine fun Y => honest E Y ω P := by
  refine .prodMk (.const _) (.prodMk (.const _) (.prodMk (.pi fun a => .pi fun p => ?_) (.pi fun j => .apply _)))
  unfold label
  split_ifs <;> fun_prop

theorem affine_in_pairs (Y : ZMod E.n × F2 → M → F2) :
    IsAffine fun x : ((Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2) × (Slot M Copy → Block E.n) ×
      (Slot M Copy → Block E.n)) × (Class → F2) => labels E Y x.2 x.1.1 x.1.2.1 x.1.2.2 := by
  refine .prodMk (.pi fun i => ?_) (.prodMk IsAffine.id.fst.snd.fst (.prodMk (.pi fun a => .pi fun p => ?_)
    (.pi fun j => (IsAffine.of_F2 fun b => Y (leftover E.n j + 1, b)).comp (by fun_prop))))
  · by_cases last : i = E.last
    · simp only [foldLast, last, Function.update_self]
      exact (IsAffine.of_additive (mul_add (foldMatrix E.n))).comp ((IsAffine.apply E.last).comp IsAffine.id.fst.fst)
    · simp only [foldLast, Function.update_of_ne last]
      exact (IsAffine.apply i).comp IsAffine.id.fst.fst
  · split_ifs
    · exact .prodMk (by fun_prop) (.prodMk (by fun_prop) (.add (by unfold fold; fun_prop)
        ((IsAffine.of_F2 fun b => Y (p + 1, b + 1) a.2.1).comp (by fun_prop))))
    · exact .const _

end Affine

scoped instance few_copies : Few fun s => Fin (s + 1) := .fin (by feasible) Nat.succ_pos

/-- The block length that locks inner keys of `m` bits: half of it exceeds the number of pairs by `s ^ 2`. -/
def needed (m s : ℕ) : ℕ := 2 * (14 * (m * (s + 1)) + s * s)

variable (E : Secure) {E₁ : Secure} {Name F : ℕ → Type} [∀ s, Fintype (F s)] {W : ℕ → ℕ}
  (inner : TableEncryption E₁ Name F W) (position : ∀ s, Name s → ZMod (E.cipher s).n)

variable (E₁) in
/-- The plaintexts of the pairs. Every bit of an inner key is sent in `s + 1` copies. -/
abbrev Plaintexts (s : ℕ) : Type := Slot (ZMod (E₁.cipher s).n) (Fin (s + 1)) → Block (E.cipher s).n

/-- An inner key and its text, for each position and each bit. -/
abbrev Boxes (s : ℕ) : Type := ZMod (E.cipher s).n × F2 → Block (E₁.cipher s).n × inner.Text s

/-- The part of the table that belongs to one position and one bit. -/
def contents (s : ℕ) (table : Name s × F2 → F s → F2) (q : ZMod (E.cipher s).n × F2) (name : Name s) : F s → F2 :=
  if position s name = q.1 then table (name, q.2) else 0

def boxes (s : ℕ) (table : Name s × F2 → F s → F2) : Law (Boxes E inner s) :=
  .pi fun q => inner.enc s (contents E position s table q)

/-- The text has the labels for the inner keys, and the inner texts. -/
abbrev Published (s : ℕ) : Type :=
  Labels (E.cipher s) (ZMod (E₁.cipher s).n) (Fin (s + 1)) × (ZMod (E.cipher s).n × F2 → inner.Text s)

def text (s : ℕ) (ω : (E.cipher s).Instance) (P : Plaintexts E E₁ s) (z : Boxes E inner s) : Published E inner s :=
  (honest (E.cipher s) (fun q => (z q).1) ω P, fun q => (z q).2)

/-- The text for the final key `k`, with matrices from the ensemble and uniform plaintexts. -/
def publish (s : ℕ) (k : Block (E.cipher s).n) (z : Boxes E inner s) :=
  ((E.ensemble s).matrices.prod (unif _)).map fun r => text E inner s ((E.cipher s).finalKey.symm k, r.1) r.2 z

/-- The boxes with zero in place of the inactive inner keys. -/
def erased (s : ℕ) (k : Block (E.cipher s).n) (table : Name s × F2 → F s → F2) : Law (Boxes E inner s) :=
  .pi fun q => (inner.enc s (contents E position s table q)).map fun z => (if q.2 = k q.1 then z.1 else 0, z.2)

/-- By Lemma 12.1(b), the text does not show whether the inactive inner keys have been erased. -/
theorem publish_erased (long : ∀ᶠ s in atTop, needed (E₁.cipher s).n s ≤ (E.cipher s).n)
    (k : ∀ s, Block (E.cipher s).n) (table : ∀ s, Name s × F2 → F s → F2) :
    (fun s => (boxes E inner position s (table s)).bind (publish E inner s (k s))) ≋
      fun s => (erased E inner position s (k s) (table s)).bind (publish E inner s (k s)) := by
  have rare : Negl fun s =>
      2 ^ Fintype.card (Slot (ZMod (E₁.cipher s).n) (Fin (s + 1))) / 2 ^ ((E.cipher s).n / 2) :=
    .two_pow_div fun c => by
      filter_upwards [long, eventually_ge_atTop c] with s long hc
      have := Nat.mul_le_mul_right s hc
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card, needed] at long ⊢
      omega
  refine (Alike.bind (fun s => boxes E inner position s (table s)) (f := fun s => publish E inner s (k s))
    (g := fun s z => publish E inner s (k s) fun q => (if q.2 = k s q.1 then (z q).1 else 0, (z q).2))
    fun z _ => .of_close rare (.of_forall fun s => ?_)).trans
    (.of_eq fun s => by rw [erased, Law.pi_map, Law.map_bind, boxes])
  have labels := close_honest (Copy := Fin (s + 1)) (E.cipher s) (E.ensemble s) ((E.cipher s).finalKey.symm (k s))
    (Y := fun q => (z s q).1) (Y' := fun q => if q.2 = k s q.1 then (z s q).1 else 0) fun i => by simp
  simpa only [publish, text, Law.map_map] using labels.map (·, fun q => (z s q).2)

/-- Without their keys, the inactive inner texts hide their contents. -/
theorem erased_alike (k : ∀ s, Block (E.cipher s).n) (table table' : ∀ s, Name s × F2 → F s → F2)
    (same : ∀ s name, table s (name, k s (position s name)) = table' s (name, k s (position s name))) :
    (fun s => erased E inner position s (k s) (table s)) ≋ fun s => erased E inner position s (k s) (table' s) := by
  unfold erased
  refine .pi fun q => ?_
  have texts := (inner.hides fun s => contents E position s (table s) (q s)).trans
    (inner.hides fun s => contents E position s (table' s) (q s)).symm
  refine (texts.map ((Easy.const fun s => (0 : Block (E₁.cipher s).n)).prodMk .id)).or_eq fun s => ?_
  by_cases active : (q s).2 = k s (q s).1
  · have equal : contents E position s (table s) (q s) = contents E position s (table' s) (q s) :=
      funext fun name => ite_congr rfl (fun h => by rw [active, ← h, same]) fun _ => rfl
    exact .inl (by rw [equal])
  · exact .inr (by simp only [ite_eq_right active, Law.map_map, and_self])

/-- Publishing is easy, so it preserves indistinguishability. -/
theorem publish_alike (k : ∀ s, Block (E.cipher s).n) {μ ν : ∀ s, Law (Boxes E inner s)} (h : μ ≋ ν) :
    (fun s => (μ s).bind (publish E inner s (k s))) ≋ fun s => (ν s).bind (publish E inner s (k s)) := by
  have easy (r : ∀ s, (E.cipher s).Matrices × Plaintexts E E₁ s) :
      Easy fun s => text E inner s ((E.cipher s).finalKey.symm (k s), (r s).1) (r s).2 :=
    .affine fun s => ((affine_in_table _ _ _).comp (.pi fun q => (IsAffine.apply q).fst)).prodMk
      (.pi fun q => (IsAffine.apply q).snd)
  have coins_first (s) (μ : Law (Boxes E inner s)) : μ.bind (publish E inner s (k s)) =
      ((E.ensemble s).matrices.prod (unif (Plaintexts E E₁ s))).bind fun r =>
        μ.map (text E inner s ((E.cipher s).finalKey.symm (k s), r.1) r.2) := Law.ext' fun φ => by
    simp only [publish, Law.ex_bind, Law.ex_map]
    exact Law.ex_comm _ _ _
  simp only [coins_first]
  exact .bind _ fun r _ => h.map (easy r)

variable (E₁) in
/-- An instance from the dense distribution, with plaintexts for which all the active entries can be read. -/
def readablePairs (s : ℕ) : Law ((E.cipher s).Instance × Plaintexts E E₁ s) :=
  ((E.instances s).prod (unif _)).cond fun r => Readable (E.cipher s) r.1 r.2

theorem mostly_readable : ∀ᶠ s in atTop,
    1 ≤ (2 : ℕ) * ((E.instances s).prod (unif (Plaintexts E E₁ s))).pr fun r => Readable (E.cipher s) r.1 r.2 := by
  obtain ⟨c, poly⟩ := polyBounded_iff_eventually.1 ((PolyBounded.const 14).mul (E₁.poly.mul E.poly))
  have decay : ∀ᶠ s : ℕ in atTop, ((s ^ c : ℕ) : ℝ) * (3 / 4) ^ (s + 1) ≤ 1 / 2 := by growth
  filter_upwards [poly, decay] with s poly decay
  have : (((E.instances s).prod (unif (Plaintexts E E₁ s))).pr fun r => ¬Readable (E.cipher s) r.1 r.2) ≤ 1 / 2 := by
    rw [Law.pr_prod]
    refine Law.ex_le_const _ fun ω => (pr_not_readable _ ω).trans (le_trans ?_ decay)
    rw [ZMod.card, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 poly) (by positivity)
  rw [Law.pr_not] at this
  push_cast
  linarith

/-- The text can be computed from known pairs and a few bits of the key. -/
theorem text_hides_key (z : ∀ s, Boxes E inner s) :
    Hard fun s => (readablePairs E E₁ s).map fun r => (text E inner s r.1 r.2 (z s), (E.cipher s).finalKey r.1.1) := by
  have hinted := (E.hard_key fun s => Slot (ZMod (E₁.cipher s).n) (Fin (s + 1))).hint (P := fun _ => Class → F2)
    (fun s r j => (E.cipher s).finalKey r.1.1 (leftover _ j + 1)) fun _ hint => hint
  intro F hF
  have := hinted _ (hF.comp ((Easy.affine fun s =>
    affine_in_pairs (Copy := Fin (s + 1)) (E.cipher s) fun q => (z s q).1).prodMk (.const fun s q => (z s q).2)))
  exact (DenseIn.cond (.const 2) (mostly_readable E)).negl_pr this

/-- The good law of the key and the text. -/
def goodLaw (s : ℕ) (table : Name s × F2 → F s → F2) : Law (Block (E.cipher s).n × Published E inner s) :=
  (boxes E inner position s table).bind fun z =>
    (readablePairs E E₁ s).map fun r => ((E.cipher s).finalKey r.1.1, text E inner s r.1 r.2 z)

theorem dense_goodLaw : ∃ C, Feasible C ∧ ∀ᶠ s in atTop,
    ∀ table (φ : Block (E.cipher s).n × Published E inner s → ℝ), (∀ z, 0 ≤ φ z) →
      (goodLaw E inner position s table).ex φ ≤ C s * (unif (Block (E.cipher s).n)).ex fun k =>
        ((boxes E inner position s table).bind (publish E inner s k)).ex fun c => φ (k, c) := by
  obtain ⟨C, dense⟩ := E.dense
  obtain ⟨D, feasible, le⟩ := (DenseIn.cond (.const 2) (mostly_readable (E₁ := E₁) E)).trans
    ((DenseIn.of_mass_le C dense).bind fun s ω => (unif (Plaintexts E E₁ s)).map (ω, ·))
  refine ⟨D, feasible, le.mono fun s le table φ nonneg => ?_⟩
  simp only [goodLaw, Law.ex_bind, Law.ex_map]
  rw [Law.ex_comm (unif _), ← Law.ex_const_mul]
  refine Law.ex_mono _ fun z => (le _ fun _ => nonneg _).trans_eq (congrArg _ ?_)
  rw [← ex_unif_equiv (E.cipher s).finalKey]
  simp only [publish, Cipher.Ensemble.instances, Law.ex_bind, Law.ex_map, Law.ex_prod, Equiv.symm_apply_apply]

/-- A way to read each bit of the active inner key at each position from the key and the labels. -/
abbrev Reader (E E₁ : Secure) (s : ℕ) : Type := ZMod (E.cipher s).n → ZMod (E₁.cipher s).n →
  Block (E.cipher s).n × Labels (E.cipher s) (ZMod (E₁.cipher s).n) (Fin (s + 1)) → F2

/-- To open the lock for a name, read the active inner key at its position, and decrypt the active inner text. -/
def unlock (s : ℕ) (read : Reader E E₁ s) (name : Name s) (z : Block (E.cipher s).n × Published E inner s) :
    F s → F2 :=
  inner.dec s name (fun m => read (position s name) m (z.1, z.2.1), z.2.2 (position s name, z.1 (position s name)))

theorem smallProgram_unlock [∀ s, Fintype (Name s)] (small_names : Small fun s => Fintype.card (Name s))
    {read : ∀ s, Reader E E₁ s} {B : ℕ → ℕ} (small_size : Small B) (size : ∀ s i m, ProgramSize (read s i m) (B s)) :
    SmallProgram fun s z (q : Name s × F s) => unlock E inner position s (read s) q.1 z q.2 := by
  obtain ⟨cost, width, _, _, program⟩ := inner.program
  have := E₁.poly
  have key (s i) : ProgramSize (fun (z : Block (E.cipher s).n × Published E inner s) m => read s i m (z.1, z.2.1)) _ :=
    .pi (ZMod.card _).le fun m => (size s i m).comp_affine (IsAffine.id.fst.prodMk IsAffine.id.snd.fst)
  have box (s q) : IsAffine fun x : Block (E₁.cipher s).n × Block (E.cipher s).n × Published E inner s =>
      (x.1, x.2.2.2 q) := IsAffine.id.fst.prodMk ((IsAffine.apply q).comp IsAffine.id.snd.snd.snd)
  have bit (s i) : IsAffine fun (z : Block (E.cipher s).n × Published E inner s) (_ : Unit) => z.1 i := by fun_prop
  exact .intro (program.mono fun s program => HasProgram.pi le_rfl (f := unlock E inner position s (read s))
    fun name => HasProgram.cases (bit s (position s name)) fun v =>
      ((program name).comp_affine (box s (position s name, v ()))).subst (key s (position s name)).hasProgram)

end Lock

open Lock in
/-- The cipher at a long enough block length gives a lock. -/
theorem Secure.lock (E : Secure) {E₁ : Secure} {Name F : ℕ → Type} [∀ s, Fintype (Name s)] [∀ s, Fintype (F s)]
    {W : ℕ → ℕ} (inner : TableEncryption E₁ Name F W) (position : ∀ s, Name s → ZMod (E.cipher s).n)
    (small_names : Small fun s => Fintype.card (Name s))
    (long : ∀ᶠ s in atTop, needed (E₁.cipher s).n s ≤ (E.cipher s).n) : Nonempty (Lock position F W) := by
  obtain ⟨c, bounded⟩ := E.bounded
  choose read size reads using fun s => exists_reader (M := ZMod (E₁.cipher s).n) (Copy := Fin (s + 1)) _ (bounded s)
  refine ⟨{
    Text := fun s => Published E inner s
    enc := fun s k table => (boxes E inner position s table).bind (publish E inner s k)
    hides := fun k table table' same => (publish_erased E inner position long k table).trans <|
      (publish_alike E inner k (erased_alike E inner position k table table' same)).trans
        (publish_erased E inner position long k table').symm
    good := goodLaw E inner position
    dense := dense_goodLaw E inner position
    dec := fun s z q => unlock E inner position s (read s) q.1 z q.2
    program := smallProgram_unlock E inner position small_names ?_ size
    correct := (mostly_readable (E₁ := E₁) E).mono fun s likely table light x hx name => ?_
    hard := fun table F hF => ?_ }⟩
  · have := Small.of_quasiPoly (quasiPoly_cipherProgramSize c E.poly)
    simp only [readerSize, Fintype.card_fin]
    small
  · obtain ⟨z, hz, hx⟩ := Law.mem_support_bind.1 hx
    obtain ⟨r, hr, rfl⟩ := Law.mem_support_map.1 hx
    have readable := ((Law.mem_support_cond (by push_cast at likely; linarith)).1 hr).2
    simp only [unlock, text, reads s _ _ _ _ _ readable]
    have entry (b) : contents E position s table (position s name, b) name = table (name, b) := ite_eq_left rfl
    exact (inner.correct s _ _ (Law.mem_support_pi.1 hz _) name (by rw [entry]; exact light _)).trans (entry _)
  · simp only [goodLaw, Law.pr_map, Law.pr_bind]
    exact Negl.ex _ fun z _ => by simpa only [Law.pr_map] using text_hides_key E inner z F hF

end CipherToDecoding
