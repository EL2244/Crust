import NoAdvice.General.Pairs

/-! # The compressing obfuscator from two scales

The generator is taken at the scale m, and the noisy tables at a scale that is U times larger. So the tables save more
than any polynomial in the size of the generator. The public string has four parts: one for the tables, one for the
generator, and the two lists of the obfuscator. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Unif

namespace ScaleFamily
variable {F : ScaleFamily} {κ : ℕ}

/-- For every m, a parameter for the tables and a much smaller one for the generator. Under the assumption `Hyp`, both
are secure. -/
structure TwoScales (F : ScaleFamily) (κ : ℕ) (Hyp : Assumption) : Type where
  (upper lower : ℕ → F.Param)
  time_upper : PTree (budget id) fun m => F.e (upper m)
  time_lower : PTree (budget id) fun m => F.e (lower m)
  le_upper : ∀ m, m + 2 ≤ F.z (upper m)
  le_lower : ∀ m, m + 2 ≤ F.z (lower m)
  ratio : ∀ m, κ * (F.p (upper m) + F.n (lower m)) ≤ F.ℓ (upper m)
  keys : ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} {m : γ → ℕ}, Hyp e' m → Negligible e' fun a => 1 / 2 ^ 2 ^ m a
  secure : ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (m : γ → ℕ), (PTree e' fun a => budget id (m a)) → Hyp e' m →
    ∀ {δ : Type} [HasInput δ] {e'' : δ → Unif.Tree} {χ : δ → γ}, Extends e'' e' χ →
      (UpToCode F.e F.tablesOk e'' fun a => upper (m (χ a))) ∧ UpToCode F.e F.generatorOk e'' fun a => lower (m (χ a))

theorem ptree_affine (c d : ℕ) : PTree (budget id) fun m => budget id (c * m + d) :=
  PTime.pair (((PTime.const c).mulNat ptime_level).addNat (.const d))
    (((ptime_two_pow.two_pow_mul c).mulNat (.const (2 ^ d))).congr fun _ => pow_add ..)

/-- The scales z = m + 2 + z₀ and Uz + z₀ are far enough apart. -/
theorem Scales.exists_twoScales {E x j g D Y : ℕ} (S : F.Scales κ fun _ _ => ThreeObjects E x j g D Y) :
    ∃ C, Nonempty (F.TwoScales κ (ThreeObjectsFrom E x j g D C Y)) := by
  have above (m : ℕ) : 1 * m + 2 ≤ S.U * m + S.U * (2 + S.z₀) :=
    Nat.add_le_add (Nat.mul_le_mul_right m S.U_pos) ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ S.U_pos))
  obtain ⟨C, below⟩ : ∃ C, ∀ m, S.U * m + S.U * (2 + S.z₀) + S.z₀ ≤ C * (m + 1) :=
    ⟨S.U + S.U * (2 + S.z₀) + S.z₀, fun m => Nat.le.intro (k := S.U + (S.U * (2 + S.z₀) + S.z₀) * m) (by ring)⟩
  refine ⟨C, ⟨{
    upper := fun m => S.param (S.U * m + S.U * (2 + S.z₀))
    lower := fun m => S.param (1 * m + 2)
    time_upper := S.time.pull _ (ptree_affine ..)
    time_lower := S.time.pull _ (ptree_affine ..)
    le_upper := fun m => by have := above m; rw [S.z_eq]; omega
    le_lower := fun m => by rw [S.z_eq]; omega
    ratio := fun m => ?_
    keys := fun h => h.1
    secure := fun m hm ⟨_, objects⟩ δ _ e'' χ hχ => ?_ }⟩⟩
  · rw [S.p_eq, S.n_eq, S.ℓ_eq]
    exact le_trans (Nat.le.intro (k := κ * S.z₀) (by ring)) (Nat.mul_le_mul_right _ S.ratio)
  · have secure (c d : ℕ) (pos : 0 < c) (le : ∀ m, c * m + d ≤ S.U * m + S.U * (2 + S.z₀)) :=
      have time := (ptree_affine c d).pull m hm
      S.secure (fun a => c * m a + d) time
        (objects _ ((F.scale.pull _ (S.time.pull _ time)).congr fun _ => by rw [S.z_eq]) fun a =>
          ⟨le_add_right (le_add_right (Nat.le_mul_of_pos_left _ pos)), (Nat.add_le_add_right (le _) _).trans (below _)⟩)
        hχ
    exact ⟨(secure _ _ S.U_pos fun _ => le_rfl).1, (secure 1 2 one_pos above).2⟩

namespace TwoScales
variable {Hyp : Assumption} {l C : F.Pair → ℕ} (X : F.Obfuscators l C) (T : F.TwoScales X.κ Hyp)

/-- The length of each of the four parts of the public string. -/
def part (m : ℕ) : ℕ :=
  F.tables.w (T.upper m) + F.generator.w (T.lower m) + 2 ^ (X.k * (F.n (T.upper m) + F.n (T.lower m)))

abbrev length (m : ℕ) : ℕ := T.part X m + T.part X m + (T.part X m + T.part X m)

theorem ptime_part : PTime (budget id) (T.part X) :=
  ((F.tables.length.pull _ T.time_upper).addNat (F.generator.length.pull _ T.time_lower)).addNat
    ((((F.points.pull _ T.time_upper).mulNat (F.points.pull _ T.time_lower)).congr fun _ => pow_add ..).two_pow_mul X.k)

theorem rarely_bad (m : ℕ) : Rare (2 ^ m) fun y : V (T.length X m) =>
    ¬X.Good (T.upper m) (T.lower m) (twoLists (Pke.left y)) (twoLists (Pke.right y)) := by
  have sure {z : ℕ} (le : m + 2 ≤ z) : 2 ^ m + 2 ≤ 2 ^ z :=
    le_trans (by have := Nat.two_pow_pos m; rw [pow_add]; omega) (Nat.pow_le_pow_right two_pos le)
  exact X.rarely_bad (T.ratio m) (sure (T.le_upper m)) (sure (T.le_lower m)) le_rfl

/-- The first half of the public string selects a pair, and the second half holds the lists of the obfuscator. -/
def setup : Setup (ext F.code fun _ => List F2 × List F2) :=
  have part := T.ptime_part X
  have lists : PTime (ext (budget id) fun m => V (T.length X m))
      fun q => (twoLists (Pke.left q.2), twoLists (Pke.right q.2)) := by
    unfold twoLists Pke.left Pke.right
    ptime
  have first := F.tables.ptree_read (T.time_upper.pull _ ptree_ext) lists.fst.fst
  have second := F.generator.ptree_read (T.time_lower.pull _ ptree_ext) lists.fst.snd
  { w := T.length X
    passes := fun q => F.Passes (T.upper q.1) (T.lower q.1) (twoLists (Pke.left q.2))
    good := fun q => X.Good (T.upper q.1) (T.lower q.1) (twoLists (Pke.left q.2)) (twoLists (Pke.right q.2))
    select := fun q => ⟨q.2.pair, twoLists (Pke.right q.1.2)⟩
    good_passes := Exists.fst
    length := (part.addNat part).addNat (part.addNat part)
    test := (F.tables.test.pull _ first).and (F.generator.test.pull _ second)
    time := ((first.node second).node lists.snd).pull _ ptree_sub
    rare := ⟨0, fun m _ => T.rarely_bad X m⟩ }

end TwoScales

/-- **Two scales give a generator, and obfuscators that save any factor c that is polynomial in its size.** The ratio κ
that the scales must have is known before they are chosen. -/
theorem exists_supply (F : ScaleFamily) : ∃ l, PTime F.small l ∧ (PBound F.code fun a => 2 ^ l a) ∧
    ∀ c, PBound (ext (fun q : Σ _ : F.Pair, List F2 × List F2 => F.small q.1) fun _ => ℕ × ℕ) c →
      ∃ (C : F.Pair → ℕ) (X : F.Obfuscators l C), ∀ {Hyp : Assumption} (T : F.TwoScales X.κ Hyp),
        (T.setup X).Supplies Hyp (fun q => F.generator.G q.1.2) X.O X.M c := by
  obtain ⟨l, hl, few, obfuscators⟩ := F.exists_obfuscators
  refine ⟨l, hl, few, fun c ⟨i, hc⟩ => ?_⟩
  -- The two numbers on which c depends are at most 2^z.
  have scale : PTime F.small fun a => 2 ^ F.z a.2.1.1 := F.scale.pull _ PTree.self.snd.fst
  obtain ⟨X⟩ := obfuscators (fun a => ((F.small a).size + 2 * 2 ^ F.z a.2.1.1 + 5) ^ i)
    (((PBound.size.add ((PBound.const 2).mul scale.pbound)).add (.const 5)).pow i)
  refine ⟨_, X, fun T => ⟨fun q good u fits => ?_, fun {γ _ e'} m hm hyp => ?_⟩⟩
  · refine (Exists.snd good).mono ((hc _).trans (Nat.pow_le_pow_left ?_ i))
    have := Nat.pow_le_pow_right two_pos (Nat.le_of_add_right_le (T.le_lower q.1))
    show (F.small (Exists.fst good).pair).size + ((enc u.1).size + (enc u.2).size + 1) + 1 + 1 ≤
      (F.small (Exists.fst good).pair).size + 2 * 2 ^ F.z (T.lower q.1) + 5
    simp only [size_enc_nat]
    omega
  · let Drawn := {q : Σ a, V ((T.setup X).w (m a)) // (T.setup X).good ⟨m q.1, q.2⟩}
    let ψ (q : Drawn) := (T.setup X).select ⟨⟨m q.1.1, q.1.2⟩, (T.setup X).good_passes q.2⟩
    have down : Extends (α' := Drawn) (sub (ext e' _) _) e' fun q => q.1.1 := Extends.val.trans .fst
    have hψ : PTree (α := Drawn) (sub (ext e' _) _) fun q => ext F.code _ (ψ q) :=
      (T.setup X).time.pull _ ((hm.ext_map fun m => V ((T.setup X).w m)).pull _ ptree_sub)
    obtain ⟨tables, generator⟩ := T.secure m hm hyp down
    exact ⟨(T.keys hyp).mono fun _ => T.rarely_bad X _, F.generator_secure (fun q => (ψ q).1.2) hψ.fst.snd generator,
      X.hides ψ hψ tables generator⟩

end ScaleFamily

theorem Setup.Supplies.less {α : Type} {e : α → Unif.Tree} {X : Setup e} {Hyp : Assumption} {n l s r b M : α → ℕ}
    {G : ∀ a, V (n a) → V (n a) × F2} {O : ∀ a, Obf (l a) (s a) (r a) (b a)} {c c' : (Σ _ : α, ℕ × ℕ) → ℕ}
    (h : X.Supplies Hyp G O M c) (le : ∀ p, c' p ≤ c p) : X.Supplies Hyp G O M c' :=
  ⟨fun p good z fits => (h.saves p good z fits).mono (le _), h.secure⟩

end NoAdvice
