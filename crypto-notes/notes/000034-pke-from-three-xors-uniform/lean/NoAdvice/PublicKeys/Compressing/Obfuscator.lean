import NoAdvice.PublicKeys.Compressing.LocalEncoding
import NoAdvice.PublicKeys.Compressing.Rows
import ThreeXors.PublicKeys.CompressingObfuscator.ObfuscatorFromCompression
import ThreeXors.PublicKeys.CompressingObfuscator.PolynomialTimeErrorRemoval

/-! # An obfuscator from compressed encodings

Independent copies give an obfuscator that errs with probability at most 1/4. A majority of copies of that one, with
pseudorandom coins and a public shift, never errs.

Two codes of the parameters occur. What is polynomial in the code e can be computed. What is polynomial in the shorter
code `small` is also a factor that the compression can afford to lose. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Unif
open scoped ContextFirst Fast

variable {α : Type} {e small : α → Unif.Tree}

/-! ## Rules for encodings that hide their input -/
namespace HidesInput
variable [HasInput α] {X Y Y' Ω Ω' Z Z' : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Z a)] [∀ a, Coded (Z' a)]
  [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] [∀ a, Finite (Ω' a)] [∀ a, Nonempty (Ω' a)] {g : ∀ a, X a → Y a}
  {E : ∀ a, X a → Ω a → Z a}

theorem mono (h : HidesInput e g E) {g' : ∀ a, X a → Y' a} (finer : ∀ a x x', g' a x = g' a x' → g a x = g a x') :
    HidesInput e g' E :=
  Secure.pull h (fun p => ⟨p.1, finer _ _ _ p.2⟩) .self

theorem map (h : HidesInput e g E) (f : ∀ a, Z a → Z' a) (hf : PTime (ext e Z) fun p => f p.1 p.2) :
    HidesInput e g fun a x ω => f a (E a x ω) :=
  Secure.map h fun p => f p.1.1

/-- The coins may be written in another way. -/
theorem rename (h : HidesInput e g E) (φ : ∀ a, Ω' a ≃ Ω a) : HidesInput e g fun a x ω => E a x (φ a ω) :=
  Secure.congr h (fun _ => law_equiv ..) fun _ => law_equiv ..

variable [∀ a, Coded (Ω a)]

/-- Independent copies hide as much as one does. -/
theorem copies (h : HidesInput e g E) {q : α → ℕ} (hq : PTime e q) (hΩ : Coins e Ω)
    (hE : PTime (ext e fun a => X a × Ω a) fun p => E p.1 p.2.1 p.2.2) :
    HidesInput e g fun a x (ω : Fin (q a) → Ω a) j => E a x (ω j) :=
  Secure.pi (ι := fun p => Fin (q p.1.1)) (fun p _ => E p.1.1 p.1.2.1) (fun p _ => E p.1.1 p.1.2.2)
    (Secure.pull h fun q => q.1)

/-- The coins may be pseudorandom. -/
theorem pseudorandom (h : HidesInput e g E) {H : ∀ a, Ω' a → Ω a} (random : LooksUniform e H)
    (hE : PTime (ext e fun a => X a × Ω a) fun p => E p.1 p.2.1 p.2.2) : HidesInput e g fun a x σ => E a x (H a σ) := by
  have uniform : Secure (ext e X) (fun p => law fun σ => E p.1 p.2 (H p.1 σ)) fun p => law (E p.1 p.2) :=
    Secure.map (Secure.weaken random) fun p => E p.1 p.2
  exact Secure.trans (uniform.pull fun p => ⟨p.1.1, p.1.2.1⟩)
    (Secure.trans h (uniform.pull fun p => ⟨p.1.1, p.1.2.2⟩).symm)

end HidesInput

namespace Compressing
reuse Pke.IndependentFactors.UTexts in ThreeXors.PublicKeys.CompressingObfuscator.ObfuscatorFromCompression :
  exists_sized exists_first
reuse Pke.IndependentFactors in ThreeXors.PublicKeys.CompressingObfuscator.PolynomialTimeErrorRemoval :
  uCirc_copies_obf ptime_copies_eval sizes

variable {n c : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2}

/-! ## Independent copies -/
section Copies
variable {n₁ n₂ Z₁ : α → ℕ} {Ω K K' A R T : α → Type}
  [∀ a, Bits (Ω a)] [∀ a, Coded (Ω a)] [∀ a, Coded (Idx (Ω a))] [∀ a, AddCommGroup (Ω a)] [∀ a, LinearBits (Ω a)]
  [∀ a, Bits (K a)] [∀ a, Coded (K a)] [∀ a, Coded (Idx (K a))] [∀ a, AddCommGroup (K a)] [∀ a, LinearBits (K a)]
  [∀ a, Bits (K' a)] [∀ a, Coded (K' a)] [∀ a, Coded (Idx (K' a))] [∀ a, AddCommGroup (K' a)] [∀ a, LinearBits (K' a)]
  [∀ a, Bits (A a)] [∀ a, Coded (A a)] [∀ a, Coded (Idx (A a))]
  [∀ a, Bits (R a)] [∀ a, Coded (R a)] [∀ a, Coded (Idx (R a))] [∀ a, AddCommGroup (R a)] [∀ a, LinearBits (R a)]
  [∀ a, Bits (T a)] [∀ a, Coded (T a)] [∀ a, Coded (Idx (T a))] [∀ a, AddCommGroup (T a)] [∀ a, LinearBits (T a)]
  [∀ a, Finite (Ω a)] [∀ a, Finite (K a)] [∀ a, Finite (K' a)] [∀ a, Finite (R a)]
  {X : ∀ a, SeededTexts (V (n₁ a)) (V (n₂ a)) (Ω a) (K a) (K' a) (A a) (R a) (T a)}

/-- **The obfuscator with the error 1/4** (the second claim of Proposition 20.3). Its inputs have m more bits than a
point of the tables, so that the work Z₀ on the seeds is shared among 2^m tables. It is secure wherever the generator
and the compression scheme are. -/
theorem exists_rough (le : PTree e small) (texts : UTexts e X Z₁) (rows : PTime small n₁) (cols : PTime small n₂)
    (step : UStep small G c) :
    ∃ Z₀, PBound e Z₀ ∧ ∀ {m s D : α → ℕ}, PTime small m → PTime small s → PTime small D → (PBound e fun a => 2 ^ m a) →
      ∃ (r b Y : α → ℕ) (O : ∀ a, Obf (m a + (n₁ a + n₂ a)) (s a) (r a) (b a)), PBound small Y ∧
        (UObf e O fun a => Y a * (Z₀ a + 2 ^ m a * Z₁ a + 1)) ∧
        (∀ a ν, 0 < D a → (X a).Correct (D a) ν → Y a * ν ≤ 1 → (O a).Errs (1 / 4)) ∧
        ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
          (LooksUniform e' fun x => G (ψ x)) → (SecureTexts e' fun x => X (ψ x)) →
          HidesCircuits e' fun x => O (ψ x) := by
  obtain ⟨Z₀, Z₂, hZ₀, aux, columns, sized⟩ := exists_sized texts
  refine ⟨Z₀, hZ₀, fun {m s D} hm hs hD contexts => ?_⟩
  -- Encode the universal circuit locally.
  let Y (a) := (Desc (m a + (n₁ a + n₂ a)) (s a) × (V (n₁ a) × V (n₂ a)) × V (m a) × V (n₁ a)) × V (n₂ a)
  have universal : PTime (ext small Y) fun p => shifted runCut p.2 := by
    have := ((PSpace.cube rows).prod (.cube cols)).pAdd
    unfold shifted runCut
    ptime [Kdm.ptime_run]
  obtain ⟨r, k, w, dec, hr, hk, hw, hdec, decodes, hides⟩ :=
    exists_wires (X := Y) (g := fun _ => shifted runCut) step (by unfold Y; ptime) hs universal
  obtain ⟨N, hN, bounds⟩ : ∃ N : α → ℕ, (PBound small fun a => N a ^ 12) ∧
      ∀ a, m a + (n₁ a + n₂ a) + s a + D a + 2 ≤ N a ∧ r a + k a ≤ N a :=
    ⟨fun a => m a + (n₁ a + n₂ a) + s a + D a + 2 + (r a + k a), by ptime,
      fun _ => ⟨Nat.le_add_right .., Nat.le_add_left ..⟩⟩
  -- All that follows is computed from the long code e.
  replace hm := hm.pull (fun a => a) le
  replace hs := hs.pull (fun a => a) le
  replace hD := hD.pull (fun a => a) le
  replace hr := hr.pull (fun a => a) le
  replace hk := hk.pull (fun a => a) le
  replace hw := hw.pull (fun a => a) le
  replace hdec : PTime (ext e fun a => V (k a)) fun p => dec p.1 p.2 := ptime_along hdec (fun a => a) le
  obtain ⟨first, reader, reads⟩ := exists_first texts (m := m) hs hk hD hdec
  obtain ⟨rows, cols, points, ⟨hΩ, hK, hK', -, hR, hT⟩, -, -, -, -, -, make, -⟩ := texts
  have hZ : Listed e fun a => V (m a) := .words hm contexts
  have hW : Listed e fun a => V (n₁ a) := .words rows (points.two_pow_of_le fun _ => Nat.le_add_right ..)
  have coins : PSpace e fun a => AllCoins (Ω a) (K a) (K' a) (R a) (m a) (n₁ a) (n₂ a) (r a) (k a) (D a) := by ptime
  have strings : PSpace e fun a => AllTexts (K a) (K' a) (T a) (m a) (n₁ a) (n₂ a) (k a) (D a) := by ptime
  obtain ⟨draw, -, hdraw, -⟩ := coins.idx.exists_isRenaming
  obtain ⟨write, hwrite, hread, -⟩ := strings.idx.exists_isRenaming
  have copy := uCirc_copy aux columns make (PSpace.cube rows).read (PSpace.cube cols).read (PSpace.cube hm).read hZ hw
  have length := PTime.len strings.idx
  refine ⟨_, _, fun a => N a ^ 12, fun a => (X a).obf (w a) (draw a) (write a) (first a), hN,
    ⟨by ptime, hs, .len coins.idx, length, ⟨_, ?maker, fun a => (sized a).maker_le (bounds a).1 (bounds a).2⟩, ?reader⟩,
    fun a ν pos correct rare => correct.errs_obf pos (reads a) (decodes a) (by have := bounds a; omega)
      (by have := bounds a; omega) rare, fun {γ _ e'} ψ hψ generator secure => ?security⟩
  case maker =>
    have pick : UProj (ext e fun a => Fin (3 * D a ^ 2))
        fun j (p : Desc (m j.1 + (n₁ j.1 + n₂ j.1)) (s j.1) × V _) => (p.1, (draw j.1).symm p.2 j.2) := by ptime
    exact hwrite.comp_circ (.pi_const (s := fun a => Z₀ a + Z₀ a + Fintype.card (V (m a)) * (k a * Z₁ a)) (by ptime)
      ((copy.pull _ ptree_ext).comp_proj pick))
  case reader =>
    have := ptime_of_proj hread (.cube length) strings
    unfold SeededTexts.obf Keys.cut Pke.left Pke.right
    ptime
  case security =>
    have data : PBits e fun a => Desc (m a + (n₁ a + n₂ a)) (s a) × (V (n₁ a) × V (n₂ a)) × V (m a) × V (n₁ a) := by
      ptime
    have space : PSpace e fun a => CopyCoins (V (n₁ a)) (V (n₂ a)) (Ω a) (K a) (K' a) (R a) (V (m a)) (r a) (k a) := by
      ptime
    have count : PTime e fun a => 3 * D a ^ 2 := by ptime
    have time := copy.ptime (by ptime) (by ptime)
    have one := secure.copy (w := fun x => w (ψ x)) (f := fun _ => runCut) (hides ψ (le.pull ψ hψ) generator)
      (data.pull ψ hψ) (hZ.pull ψ hψ) (hr.pull ψ hψ) (hk.pull ψ hψ) (hw.pull ψ hψ)
    have all := one.copies (count.pull ψ hψ) ((coins_of_space space).pull ψ hψ) (ptime_along time ψ hψ)
    have written := (all.map (fun x => write (ψ x))
      (ptime_along (ptime_of_proj hwrite strings (.cube length)) ψ hψ)).rename fun x => (draw (ψ x)).symm
    exact written.mono (g' := fun x => Notions.Description.run (n := m (ψ x) + (n₁ (ψ x) + n₂ (ψ x))) (s := s (ψ x)))
      fun _ _ _ same => funext fun _ => congrFun same _

end Copies

/-! ## The majority -/
variable {l s r b : α → ℕ} {O : ∀ a, Obf (l a) (s a) (r a) (b a)}

theorem ptime_blocks {K : α → ℕ} (hK : PTime e K) (hr : PTime e r) :
    PTime (ext e fun a => V (K a * r a)) fun p => blocks (K p.1) (r p.1) p.2 :=
  show PTime (ext e fun a => V (K a * r a)) fun p j i => p.2 (finProdFinEquiv (j, i)) by ptime

/-- K copies of an obfuscation hide the circuit if their coins are a pseudorandom stream plus a known shift y. -/
theorem majority_hides [HasInput α] (hides : HidesCircuits e O) (generator : LooksUniform e G) {K : α → ℕ}
    {y : ∀ a, Fin (K a) → V (r a)} (hn : PTime e n) (hK : PTime e K) (hr : PTime e r) (hb : PTime e b)
    (hy : PTime e y) (hG : PTime (ext e fun a => V (n a)) fun p => G p.1 p.2)
    (hO : PTime (ext e fun a => Desc (l a) (s a) × V (r a)) fun p => (O p.1).obf p.2) :
    HidesCircuits e fun a => (O a).copies (fun σ => blocks (K a) (r a) (stream (G a) (K a * r a) σ)) (y a) := by
  have long := Generator.stream (d := fun a => K a * r a) generator (by ptime) (by ptime) hG
  have split := Generator.image (B := fun a => Fin (K a) → V (r a)) long (fun a => blocks (K a) (r a))
    (fun a => law_bijective (blocks (K a) (r a)).bijective) (ptime_blocks hK hr)
  have random := Generator.image (B := fun a => Fin (K a) → V (r a)) split (fun a x => x + y a)
    fun a => law_add_right (y a)
  have one : HidesInput e (fun a (c : Desc (l a) (s a)) => Notions.Description.run (n := l a) (s := s a) (m := s a) c)
    fun a c ρ => (O a).obf (c, ρ) := hides
  have join : PTime (ext e fun a => Fin (K a) → V (b a)) fun p (q : Fin (K p.1 * b p.1)) =>
    p.2 (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 := by ptime
  have all := (one.copies hK (by ptime) hO).pseudorandom random (by ptime)
  exact (all.map (fun a => (blocks (K a) (b a)).symm) join :)

/-- **Removing the error** (the third claim of Proposition 20.3). For all public shifts but a fraction 2^-z the majority
never errs, and for every shift it is secure. -/
theorem exists_perfect {z M : α → ℕ} (h : UObf e O M) (le : PTree e small)
    (hl : PTime small l) (hs : PTime small s) (hn : PTime small n) (hz : PTime small z)
    (time : PTime (ext small fun a => V (n a)) fun p => G p.1 p.2) (pos : ∀ a, 0 < s a) :
    ∃ (L b' Y : α → ℕ) (O' : ∀ p : Σ a, V (L a), Obf (l p.1) (s p.1) (n p.1) (b' p.1)), PTime e L ∧ PBound small Y ∧
      (UObf (ext e fun a => V (L a)) O' fun p => Y p.1 * M p.1) ∧
      (∀ a, (O a).Errs (1 / 4) → ((unif (V (L a))).pr fun y => ¬(O' ⟨a, y⟩).Errs 0) ≤ 1 / 2 ^ z a) ∧
      ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → Σ a, V (L a)), (PTree e' fun x => ext e _ (ψ x)) →
        (LooksUniform e' fun x => G (ψ x).1) → (HidesCircuits e' fun x => O (ψ x).1) →
        HidesCircuits e' fun x => O' (ψ x) := by
  obtain ⟨hl', hs', hr, hb, ⟨g, maker, sum⟩, eval⟩ := h
  obtain ⟨c, hc, step⟩ := time.uCirc (f := G) (.cube hn) (by ptime)
  have count : PTime small fun a => 16 * (4 * (l a + s a + s a) ^ 2 + n a + l a + s a + z a) := by ptime
  obtain ⟨K, few, many⟩ := count.pbound.exists_ptime
  have hK : PTime e K := few.pull id le
  have hn' : PTime e n := hn.pull id le
  -- The blocks of the stream of G are the coins of the K copies.
  let H (a) (σ : V (n a)) := blocks (K a) (r a) (stream (G a) (K a * r a) σ)
  have split : UProj e fun a (x : V (K a * r a)) => blocks (K a) (r a) x :=
    show UProj e fun a (x : V (K a * r a)) j i => x (finProdFinEquiv (j, i)) by ptime
  have coins : UCirc e H fun a => K a * r a * c a :=
    split.comp_circ (UCirc.stream (step.pull id le) (by ptime) (by ptime))
  have maker' := uCirc_copies_obf hK.weaken hr.weaken hb.weaken (ptime_blocks hK hr) (maker.pull Sigma.fst ptree_ext)
    (coins.pull Sigma.fst ptree_ext)
  have eval' := ptime_copies_eval (O := fun p : Σ a, V (K a * r a) => O p.1) (H := fun p => H p.1)
    (y := fun p => blocks _ _ p.2) hK.weaken hs'.weaken hb.weaken (eval.pull _ (ptree_ext.ext_map _))
  refine ⟨fun a => K a * r a, fun a => K a * b a, fun a => K a * (c a + 4) + n a + 1,
    fun p => (O p.1).copies (H p.1) (blocks _ _ p.2), by ptime,
    ((few.pbound.mul (hc.add (.const 4))).add hn.pbound).add (.const 1),
    ⟨hl'.weaken, hs'.weaken, hn'.weaken, by ptime,
      ⟨_, maker', fun p => (sizes (lt_of_lt_of_le (by have := pos p.1; positivity) (sum p.1)) (sum p.1)).2.2⟩, eval'⟩,
    fun a errs => ?_, fun {γ _ e'} ψ hψ generator hides => ?_⟩
  · have := errs.pr_not_copies_le (H a) (many a)
    rwa [← law_bijective (blocks (K a) (r a)).bijective, pr_law] at this
  · have base : PTree e' fun x => e (ψ x).1 := hψ.fst
    have shift := (ptime_blocks hK hr).pull ψ hψ
    have hO := maker.ptime (by ptime) (by ptime)
    exact (majority_hides hides generator (K := fun x => K (ψ x).1) (hn'.pull _ base) (hK.pull _ base)
      (hr.pull _ base) (hb.pull _ base) shift (ptime_along time _ (le.pull _ base)) (ptime_along hO _ base) :)

end Compressing
end NoAdvice
