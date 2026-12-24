import NoAdvice.PublicKeys.Compressing.Obfuscator
import NoAdvice.PublicKeys.Setup
import ThreeXors.PublicKeys.Obfuscation.ObfuscatorFromBiasedEncodings

/-! # A compressing obfuscator from noisy tables

The tables lie in a space of small dimension, so their entries at a short public list of points determine most of the
others. This gives an obfuscator that is smaller than a truth table by any polynomial factor that is asked for. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Unif Compressing
open scoped ContextFirst Fast

variable {α : Type} {e small : α → Unif.Tree} {n₁ n₂ n c d σ D z : α → ℕ} {Ω K K' A R : α → Type}

/-- The noisy tables X are secure against algorithms. -/
structure SecureTables [HasInput α] (e : α → Unif.Tree) {W I : α → Type} [∀ a, Coded (W a)] [∀ a, Finite (W a)]
    [∀ a, Coded (I a)] [∀ a, Finite (I a)] [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
    [∀ a, Coded (K a)] [∀ a, Finite (K a)] [∀ a, Nonempty (K a)] [∀ a, Coded (K' a)] [∀ a, Finite (K' a)]
    [∀ a, Nonempty (K' a)] [∀ a, Finite (R a)] [∀ a, Nonempty (R a)]
    (X : ∀ a, SeededTables (W a) (I a) (Ω a) (K a) (K' a) (A a) (R a) (d a)) : Prop where
  /-- On the selected columns, the coins of a row look uniform. -/
  coin : Secure e (fun a => law fun p : K' a × Ω a => (p.1, (X a).columns p.1 * (X a).coin p.1 p.2))
    fun a => law fun p : K' a × (I a → F2) => (p.1, (X a).columns p.1 * p.2)
  /-- Programs with the same table have noisy tables that look alike on the selected points. -/
  table : Secure (sub (ext e fun a => K' a × Cellwise (W a) (I a) (Ω a) × Cellwise (W a) (I a) (Ω a))
      fun p => p.2.2.1.table ((X p.1).coin p.2.1) = p.2.2.2.table ((X p.1).coin p.2.1))
    (fun p => law fun q : K p.1.1 × R p.1.1 =>
      (q.1, (X p.1.1).ind q.1 * (X p.1.1).table ((X p.1.1).aux (q.1, p.1.2.1), p.1.2.2.1) q.2))
    fun p => law fun q : K p.1.1 × R p.1.1 =>
      (q.1, (X p.1.1).ind q.1 * (X p.1.1).table ((X p.1.1).aux (q.1, p.1.2.1), p.1.2.2.2) q.2)

variable
  [∀ a, Bits (Ω a)] [∀ a, Coded (Ω a)] [∀ a, Coded (Idx (Ω a))] [∀ a, AddCommGroup (Ω a)] [∀ a, LinearBits (Ω a)]
  [∀ a, Bits (K a)] [∀ a, Coded (K a)] [∀ a, Coded (Idx (K a))] [∀ a, AddCommGroup (K a)] [∀ a, LinearBits (K a)]
  [∀ a, Bits (K' a)] [∀ a, Coded (K' a)] [∀ a, Coded (Idx (K' a))] [∀ a, AddCommGroup (K' a)] [∀ a, LinearBits (K' a)]
  [∀ a, Bits (A a)] [∀ a, Coded (A a)] [∀ a, Coded (Idx (A a))]
  [∀ a, Bits (R a)] [∀ a, Coded (R a)] [∀ a, Coded (Idx (R a))] [∀ a, AddCommGroup (R a)] [∀ a, LinearBits (R a)]
  [∀ a, Finite (Ω a)] [∀ a, Finite (K a)] [∀ a, Finite (K' a)] [∀ a, Finite (R a)]
  {X : ∀ a, SeededTables (V (n₁ a)) (V (n₂ a)) (Ω a) (K a) (K' a) (A a) (R a) (d a)} {G : ∀ a, V (n a) → V (n a) × F2}

/-- The entries of q noisy tables at a list J of points are as secure as one whole table (the last step of
Proposition 20.2). -/
theorem SecureTables.texts [HasInput α] (h : SecureTables e X) (tables : UTables e X σ)
    (zero : ∀ a k', (X a).coin k' 0 = 0) {M q : α → ℕ} {J : ∀ a, Fin (M a) → V (n₁ a) × V (n₂ a)} (hJ : PTime e J)
    (hq : PTime e q) (solve : ∀ a, (Fin (M a) → V (d a)) → V (d a) → V (M a)) :
    SecureTexts e fun a => (X a).texts (J a) (solve a) (q a) := by
  have rows := tables.listed_rows
  have cols := tables.listed_cols
  have := hJ.listed
  obtain ⟨_, hn₂, -, -, ⟨hΩ, hK, hK', _, hR⟩, coin, columns, _, -, _, table⟩ := tables
  have := coins_of_space hR
  have := UCirc.ptime table (by ptime) (by ptime)
  refine ⟨⟨rows, cols, (PSpace.cube hn₂).read⟩, ⟨coins_of_space hΩ, coins_of_space hK, coins_of_space hK', by ptime⟩,
    ⟨hΩ.pAdd.zero, coin, columns, by unfold SeededTables.texts; ptime, by unfold SeededTables.texts; ptime⟩,
    zero, h.coin, ?_⟩
  exact Secure.samples (ι := fun p => Fin (q p.1.1))
    (fun p _ k ρ j =>
      (X p.1.1).ind k (J p.1.1 j) * (X p.1.1).table ((X p.1.1).aux (k, p.1.2.1), p.1.2.2.1) ρ (J p.1.1 j))
    (fun p _ k ρ j =>
      (X p.1.1).ind k (J p.1.1 j) * (X p.1.1).table ((X p.1.1).aux (k, p.1.2.1), p.1.2.2.2) ρ (J p.1.1 j))
    (h.table.map fun p y => (y.1, fun j => y.2 (J p.1.1 j))).weaken

/-- The count of sizes. One compressed table costs Z₁, the seeds cost Z₀, and the two rounds of copies cost the factors
Y₁ and Y₂. If a table saves more than all these factors, then the obfuscator saves the factor C. -/
theorem Compressing.savings {C Y₁ Y₂ Y F P Z₀ Z₁ m N : ℕ} (factors : (C + 1) * ((Y₂ + 1) * Y₁) ≤ Y)
    (maker : Z₁ ≤ F * P) (pos : 0 < Z₁) (seeds : Z₀ < 2 ^ m) (saving : Y * (2 * F) * P ≤ 2 ^ N) :
    Y₁ ≤ 2 ^ N ∧ C * (Y₂ * (Y₁ * (Z₀ + 2 ^ m * Z₁ + 1))) ≤ 2 ^ (m + N) := by
  rw [mul_assoc Y, mul_assoc 2] at saving
  replace saving := (Nat.mul_le_mul factors (Nat.mul_le_mul_left 2 maker)).trans saving
  have short : Z₀ + 2 ^ m * Z₁ + 1 ≤ 2 ^ m * Z₁ + 2 ^ m * Z₁ := by
    have := Nat.le_mul_of_pos_right (2 ^ m) pos
    omega
  constructor
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans saving))
  · calc _ ≤ (C + 1) * ((Y₂ + 1) * (Y₁ * (2 ^ m * Z₁ + 2 ^ m * Z₁))) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_left _ short))
      _ = 2 ^ m * ((C + 1) * ((Y₂ + 1) * Y₁) * (2 * Z₁)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ saving).trans_eq (pow_add ..).symm

/-- **The compressing obfuscator.** Ask for any factor C that is polynomial in the small code. If the tables save a
larger such factor Y, then for nearly all pairs of public strings the obfuscator saves the factor C. It is secure
wherever the tables and the generator are. -/
theorem exists_compressing (le : PTree e small) (tables : UTables e X σ) (rows : PTime small n₁) (cols : PTime small n₂)
    (step : UStep small G c) (hD : PTime small D) (hz : PTime small z) :
    ∃ Z₀, PBound e Z₀ ∧ ∀ {m C : α → ℕ}, PTime small m → (PBound e fun a => 2 ^ m a) → PBound small C →
      ∃ (Y L : α → ℕ) (s r b M : (Σ _ : α, List F2 × List F2) → ℕ)
        (O : ∀ p, Obf (m p.1 + (n₁ p.1 + n₂ p.1)) (s p) (r p) (b p)),
        PBound small Y ∧ PBound e L ∧ UObf (ext e fun _ => List F2 × List F2) O M ∧
        (∀ a, 0 < D a → (X a).Correct (D a) (1 / D a) → 0 < σ a → Z₀ a < 2 ^ m a →
          Y a * (σ a * (len (Cellwise (V (n₁ a)) (V (n₂ a)) (Ω a)) + len (R a) + d a)) ≤ 2 ^ (n₁ a + n₂ a) → ∀ B ≥ L a,
          ((unif (V B × V B)).pr fun y =>
            ¬Saves (O ⟨a, List.ofFn y.1, List.ofFn y.2⟩) (M ⟨a, List.ofFn y.1, List.ofFn y.2⟩) (C a)) ≤
            1 / 2 ^ z a + 1 / 2 ^ z a) ∧
        ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → Σ _ : α, List F2 × List F2),
          (PTree e' fun x => ext e _ (ψ x)) → (∀ x k', (X (ψ x).1).coin k' 0 = 0) →
          (LooksUniform e' fun x => G (ψ x).1) → (SecureTables e' fun x => X (ψ x).1) →
          HidesCircuits e' fun x => O (ψ x) := by
  have := tables.dim
  have := tables.rows
  have := tables.cols
  have : PTime e D := hD.pull id le
  have : PTime e z := hz.pull id le
  -- The list has M points, and q tables vote on each entry.
  let M (a : α) := 4 * D a * (d a + z a + D a)
  let q (a : α) := (n₁ a + n₂ a) * D a ^ 2
  have hM : PTime e M := by unfold M; ptime
  have hq : PTime small q := by unfold q; ptime
  have votes : PTime small fun a => q a * (12 * D a * (1 + z a + D a) + 1) + 1 := by ptime
  have lists : PSpace e fun a => Fin (M a) → V (n₁ a) × V (n₂ a) := by ptime
  obtain ⟨solve, solves, texts⟩ := tables.exists_uTexts hM (hq.pull id le)
  -- For every list there are an obfuscator O₁ with the error 1/4 and, for every shift, a majority O₂ of its copies.
  have up : PTree (fun p : Σ a, Fin (M a) → V (n₁ a) × V (n₂ a) => small p.1) fun p => small p.1 := .self
  obtain ⟨Z₀, hZ₀, rough⟩ := exists_rough (le.pull _ ptree_ext) texts (rows.pull _ up) (cols.pull _ up) (step.pull _ up)
  obtain ⟨Z₀', hZ₀', seeds⟩ := hZ₀.exists_forall_le lists.bounded
  refine ⟨Z₀', hZ₀', fun {m C} hm contexts hC => ?_⟩
  obtain ⟨s, hs, gates⟩ := (hC.add (.const 1)).exists_ptime
  obtain ⟨r, b, Y₁, O₁, hY₁, hO₁, errs, hides₁⟩ :=
    rough (hm.pull _ up) (hs.pull _ up) (hD.pull _ up) (contexts.pull _ ptree_ext)
  obtain ⟨L₂, b', Y₂, O₂, hL₂, hY₂, hO₂, perfect, hides₂⟩ :=
    Compressing.exists_perfect (G := fun p => G p.1) hO₁ (le.pull _ ptree_ext)
      ((hm.addNat (rows.addNat cols)).pull _ up) (hs.pull _ up) (step.seed.pull _ up) (hz.pull _ up)
      (step.pull _ up).ptime fun p => (Nat.succ_pos _).trans_le (gates p.1)
  obtain ⟨i, factors⟩ := ((hC.pull _ up).add (.const 1)).mul ((hY₂.add (.const 1)).mul hY₁)
  -- The first public string gives the list, and the second gives the shift.
  obtain ⟨L₁, list, hL₁, hlist⟩ := lists.exists_rename
  obtain ⟨L₂', hL₂', shifts⟩ := hL₂.pbound.exists_forall_le lists.bounded
  let φ (p : Σ _ : α, List F2 × List F2) : Σ p, V (L₂ p) :=
    ⟨⟨p.1, (list p.1).symm (prefixOf _ p.2.1)⟩, prefixOf _ p.2.2⟩
  have hφ : PTree (ext e fun _ => List F2 × List F2) fun p => ext (ext e _) _ (φ p) := by
    have first : PTree (ext e fun _ => List F2 × List F2) fun p => ext e _ (φ p).1 :=
      ptree_ext.node (hlist.symm.ptime (by unfold prefixOf; ptime))
    exact first.node (PTime.lam (.fin (hL₂.pull _ first)) (show PTime _ fun q : Σ p, Fin (L₂ (φ p).1) =>
      q.1.2.2.getD q.2 0 by ptime))
  refine ⟨_, _, _, _, _, _, fun p => O₂ (φ p),
    (((PBound.size (e := small)).add (.const 1)).pow i).mul ((PBound.const 2).mul votes.pbound), hL₁.pbound.add hL₂',
    uObf_pull hO₂ φ hφ, fun a pos correct point context saving B long => ?saves,
    fun ψ hψ zero generator secure => ?security⟩
  case security =>
    have hφψ := hφ.pull ψ hψ
    exact hides₂ (fun x => φ (ψ x)) hφψ generator (hides₁ (fun x => (φ (ψ x)).1) hφψ.fst generator
      (secure.texts (tables.pull _ hψ.fst) zero hφψ.fst.snd (hq.pull _ (le.pull _ hψ.fst)) _))
  case saves =>
    -- Nearly every list spans, and then nearly every shift removes the error.
    have uniform := (law_comp (law_prefixOf ((Nat.le_add_right ..).trans long)) _).trans
      (law_bijective (list a).symm.bijective)
    refine pr_pair_le_add (fun y => (X a).Spans ((list a).symm (prefixOf _ (List.ofFn y))) (1 / D a)) (by positivity)
      ((pr_of_unif uniform fun J => ¬(X a).Spans J (1 / D a)).trans_le (SeededTables.pr_not_spans (X a) pos le_rfl))
      fun y spans => ?_
    let J := (list a).symm (prefixOf _ (List.ofFn y))
    have cells : 0 < len (Cellwise (V (n₁ a)) (V (n₂ a)) (Ω a)) := by simp [len_prod, len_fun]
    obtain ⟨few, short⟩ := savings (factors ⟨a, J⟩)
      (Schemes.maker_le (q := q a) (D := D a) (d := d a) (z := z a) (r := len (R a)) point cells)
      (Nat.add_pos_right _ cells) ((seeds ⟨a, J⟩).trans_lt context) saving
    have rare := perfect ⟨a, J⟩
      (errs ⟨a, J⟩ _ pos (correct.texts (by positivity) (solves a) spans) (Schemes.error_le pos few))
    rw [← pr_of_unif (law_prefixOf ((shifts ⟨a, J⟩).trans ((Nat.le_add_left ..).trans long)))] at rare
    refine le_trans (Law.pr_mono _ fun y => mt fun exact => ?_) rare
    exact ⟨(Nat.le_succ _).trans (gates a), short, exact⟩

end NoAdvice
