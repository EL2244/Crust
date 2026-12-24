import CipherToDecoding.Garbling.Hiding
import CipherToDecoding.Lock.Defs
import CipherToDecoding.Programs.Rules

/-!
# The problem that is given to the decoder

Steps 5 and 6 of Proposition 13.1. The solutions of the pads are locked under the bits of the key, and the garbled
program is the one that opens the lock. The matrix lists the columns of the wires, and the answer lists their values.

The matrix is pseudorandom given the answer. The matrix and the syndrome can be computed from the text, while the answer
contains the key, so the answer is hard to find.
-/

noncomputable section
namespace CipherToDecoding.Garbling
open Complexity Filter Matrix

variable {n t cost width : ℕ → ℕ} [∀ s, NeZero (n s)] {R : ℕ → Type} [∀ s, Fintype (R s)] [Few R] {planted : Planted R}
  (lock : Lock (fun s => (keyBit : Monomial (n s) (t s) → _)) planted.Col planted.weight)
  {P : ∀ s, Program (Block (n s) × lock.Text s) (cost s) (width s)} [Few fun s => Monomial (n s) (t s)]
  [Few fun s => Gate (P s) (t s)] (G : ∀ s, Forms (P s) (t s))
  {dec : ∀ s, Block (n s) × lock.Text s → Monomial (n s) (t s) × planted.Col s → F2} (O : ∀ s, Outputs (P s) (dec s))

variable (P) in
/-- The pads and the gadgets. -/
abbrev Coins (s : ℕ) : Type :=
  (Monomial (n s) (t s) × F2 → Sample (R s) (planted.Col s)) × (Gate (P s) (t s) → Sample (R s) (planted.Col s))

variable (P) in
/-- Draw the coins, and then a key and a text for the table of the solutions of the pads. -/
def experiment (s : ℕ) (keyed : (Monomial (n s) (t s) × F2 → planted.Col s → F2) → Law (Block (n s) × lock.Text s)) :
    Law (Coins lock P s × Block (n s) × lock.Text s) :=
  (((planted.joint s).iid _).prod ((planted.joint s).iid _)).bind fun γ =>
    (keyed fun q => (γ.1 q).2).map fun z => (γ, z)

/-- The matrix that is given to the decoder. -/
def matrix (s : ℕ) (γ : Coins lock P s) (c : lock.Text s) :
    Matrix (R s) (Wire (P s) (t s) ⊕ Gate (P s) (t s) × planted.Col s) F2 :=
  fun r w => columns (G s) (O s) γ.1 γ.2 c w r

/-- The vector that the decoder should find. -/
def answer (s : ℕ) (γ : Coins lock P s) (z : Block (n s) × lock.Text s) :
    Wire (P s) (t s) ⊕ Gate (P s) (t s) × planted.Col s → F2 :=
  solution (G s) ((G s).shares γ.2 z.1) z

theorem easy_matrix (γ : ∀ s, Coins lock P s) : Easy fun s => matrix lock G O s (γ s) := by
  refine .matrix fun r w => Easy.apply (f := fun s c => columns (G s) (O s) (γ s).1 (γ s).2 c (w s))
    (.affine fun s => ?_) r
  rcases w s with w | a
  · exact ((IsAffine.const _).add
      (affine_combination (fun j b => (IsAffine.apply w).comp ((G s).affine_coeff j b)) _)).add
      (affine_combination (fun q i => (IsAffine.apply w).comp ((O s).affine_coeff q i)) _)
  · exact .const fun r => ((γ s).2 a.1).1.1 r a.2

theorem easy_answer (easy : Easy fun s => (P s).value) (γ : ∀ s, Coins lock P s) (k : ∀ s, Block (n s)) :
    Easy fun s c => answer lock G s (γ s) (k s, c) := by
  refine Easy.comp (g := fun s (v : (P s).Node → F2) => Sum.elim
    (Sum.elim (mon (t s) (k s)) fun j : Gate (P s) (t s) => v j.1 * ∏ i ∈ j.2.val, k s i)
    fun a : Gate (P s) (t s) × planted.Col s => v a.1.1 * (G s).full a.1 * (G s).shares (γ s).2 (k s) a.1 a.2)
    (.proj fun s => ?_) (easy.comp ((Easy.const k).prodMk .id))
  have times (x : F2) {f : ((P s).Node → F2) → F2} (h : IsProj f) : IsProj fun v => f v * x := by
    simpa only [mul_comm] using h.const_mul x
  exact .sumElim (.sumElim (.const _) (.pi fun j => times _ (.apply j.1)))
    (.pi fun a => times _ (times _ (.apply a.1.1)))

variable (P) in
/-- The coins, when the key and the pads that it selects are fixed. -/
def freshCoins (s : ℕ) (k : Block (n s)) (active : Monomial (n s) (t s) × F2 → Sample (R s) (planted.Col s)) :
    Law (Coins lock P s) :=
  (((planted.joint s).iid _).prod ((planted.joint s).iid _)).map fun ω => (merge k active ω.1, ω.2)

section Fixed
variable (enough : ∀ s, planted.weight s ≤ 2 ^ t s) (k : ∀ s, Block (n s))
  (active : ∀ s, Monomial (n s) (t s) × F2 → Sample (R s) (planted.Col s))
include enough

/-- The matrix is pseudorandom given the answer if the key, the active pads and the text are fixed. -/
theorem hidden_of_fixed_text (c : ∀ s, lock.Text s) : Hidden fun s =>
    (freshCoins lock P s (k s) (active s)).map fun γ => (answer lock G s γ (k s, c s), matrix lock G O s γ (c s)) := by
  have transposed := (hidden_columns planted G k c active O enough).map
    (Y' := fun s => Matrix (R s) (Wire (P s) (t s) ⊕ Gate (P s) (t s) × planted.Col s) F2)
    (g := fun s p => of fun r w => p.2 w r) .id (.matrix fun r w => (Easy.id.snd.apply w).apply r)
    (.of_forall fun _ _ => law_bijective
      (Function.bijective_iff_has_inverse.2 ⟨fun H w r => H r w, fun _ => rfl, fun _ => rfl⟩))
  refine transposed.congr fun s => ?_
  rw [freshCoins, Law.map_map, Law.map_map]
  exact Law.map_congr _ fun ω => rfl

/-- The text need not be fixed, because the lock hides the inactive pads. -/
theorem hidden_of_fixed_key (easy : Easy fun s => (P s).value) : Hidden fun s =>
    (freshCoins lock P s (k s) (active s)).bind fun γ => (lock.enc s (k s) fun q => (γ.1 q).2).map fun c =>
      (answer lock G s γ (k s, c), matrix lock G O s γ c) := by
  -- compare with a text that is drawn independently of the fresh coins
  have independent := Hidden.bind (fun s => lock.enc s (k s) fun q => (active s q).2)
    (f := fun s c => (freshCoins lock P s (k s) (active s)).map fun γ =>
      (answer lock G s γ (k s, c), matrix lock G O s γ c))
    fun c _ => hidden_of_fixed_text lock G O enough k active c
  refine independent.of_alike <| .trans (.bind _ (g := fun s γ => (lock.enc s (k s) fun q => (active s q).2).map
    fun c => (answer lock G s γ (k s, c), matrix lock G O s γ c)) fun γ fresh => ?_) (.of_eq fun s => ?_)
  · refine (lock.hides k _ _ fun s S => ?_).map ((easy_answer lock G easy γ k).prodMk (easy_matrix lock G O γ))
    obtain ⟨ω, -, same⟩ := Law.mem_support_map.1 (fresh s)
    simp [← same, merge]
  · exact Law.ext' fun φ => by simpa only [Law.ex_bind, Law.ex_map] using Law.ex_comm _ _ _

end Fixed

/-- **Step 5.** The matrix is pseudorandom given the answer. -/
theorem hidden_matrix (enough : ∀ s, planted.weight s ≤ 2 ^ t s) (easy : Easy fun s => (P s).value) :
    Hidden fun s => (experiment lock P s (lock.real s)).map fun ω =>
      (answer lock G s ω.1 ω.2, matrix lock G O s ω.1 ω.2.2) := by
  have fixed := Hidden.bind (fun s => (unif (Block (n s))).prod ((planted.joint s).iid (Monomial (n s) (t s) × F2)))
    (f := fun s x => (freshCoins lock P s x.1 x.2).bind fun γ => (lock.enc s x.1 fun q => (γ.1 q).2).map fun c =>
      (answer lock G s γ (x.1, c), matrix lock G O s γ c))
    fun x _ => hidden_of_fixed_key lock G O enough (fun s => (x s).1) (fun s => (x s).2) easy
  refine fixed.congr fun s => Law.ext' fun φ => ?_
  simp only [experiment, Lock.real, freshCoins, Law.ex_bind, Law.ex_map]
  rw [Law.ex_comm]
  simp only [Law.ex_prod]
  exact Law.ex_congr _ fun k => ex_merge _ k _

/-- **Step 6.** Under the good law, a decoder would find the key from the text. -/
theorem hard_answer (pos : ∀ s, 0 < t s) (same : ∀ᶠ s in atTop, dec s = lock.dec s) :
    Hard fun s => (experiment lock P s (lock.good s)).map fun ω =>
      ((matrix lock G O s ω.1 ω.2.2, matrix lock G O s ω.1 ω.2.2 *ᵥ answer lock G s ω.1 ω.2),
        answer lock G s ω.1 ω.2) := by
  intro F hF
  simp only [experiment, Law.pr_map, Law.pr_bind]
  refine Negl.ex _ fun γ hγ => ?_
  choose known affine total using fun s => total_columns (G s) (O s) (γ s).1 (γ s).2
  have readKey : Easy fun s (e : Wire (P s) (t s) ⊕ Gate (P s) (t s) × planted.Col s → F2) (i : ZMod (n s)) =>
      e (.inl (.inl ⟨{i}, le_rfl, pos s⟩)) := .proj fun _ => .pi fun _ => .apply _
  refine (lock.hard (fun s q => ((γ s).1 q).2) _
    (readKey.comp (hF.comp ((easy_matrix lock G O γ).prodMk (.affine affine))))).of_le ?_
  filter_upwards [same, lock.correct, planted.solves] with s same correct solves
  have pads (q) := solves _ (Law.mem_support_pi.1 (Law.mem_support_prod.1 (hγ s)).1 q)
  rw [Law.pr_map]
  refine Law.pr_mono_support _ fun z hz found => ?_
  have opens : Opens (dec s) (γ s).1 z := fun S => by rw [same, correct _ (fun q => (pads q).2) z hz, (pads _).1]
  have syndrome : matrix lock G O s (γ s) z.2 *ᵥ answer lock G s (γ s) z = known s z.2 :=
    (mulVec_eq_total _ _).trans (total s z opens)
  rw [syndrome] at found
  dsimp only
  rw [found]
  exact funext fun i => Finset.prod_singleton _ _

theorem dense_experiment :
    DenseIn (fun s => experiment lock P s (lock.good s)) fun s => experiment lock P s (lock.real s) :=
  lock.dense.imp fun _ h => ⟨h.1, h.2.mono fun s dense φ nonneg => by
    simp only [experiment, Lock.real, Law.ex_bind, Law.ex_map]
    rw [← Law.ex_const_mul]
    exact Law.ex_mono _ fun γ => dense _ (fun z => φ (γ, z)) fun _ => nonneg _⟩

/-- A gate and its auxiliary wires are all zero unless its node is non-zero, and then at most two of them are 1. -/
theorem hammingNorm_answer (s : ℕ) (γ : Coins lock P s) (z : Block (n s) × lock.Text s) :
    hammingNorm (answer lock G s γ z) ≤
      Fintype.card (Monomial (n s) (t s)) + 2 * (cost s * Fintype.card {S : Finset (ZMod (n s)) // S.card ≤ t s}) := by
  have gates (f : Gate (P s) (t s) → F2) := Weight.tensor_le (b := fun v S => f (v, S)) ((P s).sparse z)
    fun _ => hammingNorm_le_card_fintype
  rw [Weight.sum_type, Weight.sum_type, two_mul, add_assoc]
  exact add_le_add hammingNorm_le_card_fintype (add_le_add (gates fun j => ∏ i ∈ j.2.val, z.1 i)
    ((Weight.tensor_le (b := (G s).shares γ.2 z.1) (gates (G s).full) fun _ => hammingNorm_share _ _).trans_eq
      (mul_one _)))

end CipherToDecoding.Garbling
