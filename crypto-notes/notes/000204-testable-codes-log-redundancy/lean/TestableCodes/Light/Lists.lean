import TestableCodes.Chance
import TestableCodes.Construction

/-!
# Local lists (Section 6.1)

If every window is light, then each has a short list of errors that explains its checks. What the window shows of these
errors is unique. So the lists put a well-defined set of symbols at every coordinate. At a small fraction of the
coordinates, two errors have the same symbol and cancel. The other coordinates form the set `O`.

We allow lists of any size `D`, and `O` is then `D² δ`-saturated. The paper's `η` is this number for the size `2 D`.
-/

noncomputable section

namespace TestableCodes
open Function

variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν n K D : ℕ} {δ : ℝ} {Λ : LocalCodes F r δ}
  {Z : Labels Λ ν n} {W : Set (G F ν)} {w x x' : Word n}

/-- A **list** of at most `D` errors for each window, which explains the word `w` there. The members of a list are the
positions at which it is nonzero. The paper's `S (W)` consists of the fragments of their labels that the window shows.
The last two fields record how `D` compares with the constants. -/
structure LocalLists (Z : Labels Λ ν n) (K D : ℕ) (w : Word n) where
  list : WindowType → G F ν → Word n
  short : ∀ t g, hammingNorm (list t g) ≤ D
  explains : ∀ t g, Explains (Z.localChecks K (window t g)) (list t g) w
  /-- The fragments are distinct. -/
  distinct : ∀ {t g z z'}, list t g z ≠ 0 → list t g z' ≠ 0 → (window t g).EqOn (Z.label z) (Z.label z') → z = z'
  degree_large : 2 * D ≤ K
  δ_small : D ^ 2 * δ ≤ 1 / 300

/-! ## The lists exist, and are unique -/

namespace Labels

/-- Errors that look alike through a window can be moved to one position, where they cancel in pairs. -/
theorem exists_list (light : weight (Z.localChecks K W) w ≤ D) :
    ∃ x, hammingNorm x ≤ D ∧ Explains (Z.localChecks K W) x w ∧
      ∀ z z', x z ≠ 0 → x z' ≠ 0 → W.EqOn (Z.label z) (Z.label z') → z = z' := by
  obtain ⟨x, short, explains⟩ := weight_le_iff.1 light
  let fragment (z : Position n) (a : W) := Z.label z a
  have fragment_eq {z z'} : fragment z = fragment z' ↔ W.EqOn (Z.label z) (Z.label z') := by
    simp [fragment, funext_iff, Set.EqOn]
  let move (z : Position n) := invFun fragment (fragment z)
  have alike (z : Position n) : fragment (move z) = fragment z := invFun_eq ⟨z, rfl⟩
  refine ⟨push move x, (hammingNorm_push_le _ _).trans short, fun p hp => ?_, fun _ _ hz hz' same => ?_⟩
  · have unchanged (z : Position n) : p (move z) = p z :=
      apply_eq_of_forms_eq hp (Z.eqOn_iff_forms_eq.1 (fragment_eq.1 (alike z)))
    simpa only [dotProduct_push, unchanged] using explains p hp
  · obtain ⟨z, -, rfl⟩ := exists_of_push_ne_zero hz
    obtain ⟨z', -, rfl⟩ := exists_of_push_ne_zero hz'
    rw [← fragment_eq, alike, alike] at same
    exact congrArg (invFun fragment) same

theorem nonempty_localLists (large : 2 * D ≤ K) (small : D ^ 2 * δ ≤ 1 / 300)
    (light : ∀ t g, weight (Z.localChecks K (window t g)) w ≤ D) : Nonempty (LocalLists Z K D w) := by
  choose list short explains distinct using fun t g => Z.exists_list (light t g)
  exact ⟨list, short, explains, distinct _ _ _ _, large, small⟩

/-- Two short explanations of a word show the same in `W`. Here `φ z` is what `W` shows of the label of `z`. -/
theorem push_eq_of_explains {Y : Type} [Finite Y] {φ : Position n → Y}
    (shows : ∀ z z', φ z = φ z' ↔ W.EqOn (Z.label z) (Z.label z'))
    (explains : Explains (Z.localChecks K W) x w) (explains' : Explains (Z.localChecks K W) x' w)
    (short : hammingNorm x ≤ D) (short' : hammingNorm x' ≤ D) (large : 2 * D ≤ K) : push φ x = push φ x' :=
  Explains.push_eq (fun z z' => (shows z z').trans Z.eqOn_iff_forms_eq)
    (fun p hp => (explains p hp).trans (explains' p hp).symm) (by omega)

end Labels

namespace LocalLists
variable (L : LocalLists Z K D w) {t t' : WindowType} {g g' a b : G F ν} {z z' : Position n}

/-! ## The symbols at a coordinate -/

/-- Conjugate sets have the same checks. So a list explains the word on any set that has a conjugate in its window. -/
theorem explains_of_smul_mem (τ : Torus F) (inside : ∀ a ∈ W, τ • a ∈ window t g) :
    Explains (Z.localChecks K W) (L.list t g) w :=
  have forms : Z.forms W ≤ Z.forms (window t g) := Z.forms_le fun a ha => ⟨τ⁻¹, τ • a, inside a ha, inv_smul_smul τ a⟩
  (L.explains t g).mono (reedMuller_mono forms le_rfl)

theorem explains_of_subset (inside : W ⊆ window t g) : Explains (Z.localChecks K W) (L.list t g) w :=
  L.explains_of_smul_mem 1 fun a ha => by simpa using inside ha

theorem explains_singleton (ha : a ∈ window t g) : Explains (Z.localChecks K {a}) (L.list t g) w :=
  L.explains_of_subset (Set.singleton_subset_iff.2 ha)

/-- The set `S (g)` of the **symbols** at `g`, given by its indicator. They are the values that an odd number of members
of a list take at `g`. We read them off one particular window, but any short explanation gives the same. -/
def symbols (g : G F ν) : F → F₂ := push (Z.label · g) (L.list (.left 0) g)

theorem symbols_eq_push (explains : Explains (Z.localChecks K {g}) x w) (short : hammingNorm x ≤ D) :
    L.symbols g = push (Z.label · g) x :=
  Z.push_eq_of_explains (by simp) (L.explains_singleton (mem_window_self ..)) explains (L.short ..) short L.degree_large

theorem symbols_eq_push_list (ha : a ∈ window t g) : L.symbols a = push (Z.label · a) (L.list t g) :=
  L.symbols_eq_push (L.explains_singleton ha) (L.short t g)

/-- The labels pass their symmetry on to the lists of every word, whoever chose the word. -/
theorem symbols_smul (τ : Torus F) (g : G F ν) : L.symbols (τ • g) = push (Z.χ τ * ·) (L.symbols g) := by
  have explains : Explains (Z.localChecks K {τ • g}) (L.list (.left 0) g) w :=
    L.explains_of_smul_mem τ⁻¹ (by simp [mem_window_self])
  rw [L.symbols_eq_push explains (L.short ..), symbols, push_push]
  simp only [Z.label_smul]

theorem exists_member (ha : a ∈ window t g) {y : F} (hy : L.symbols a y ≠ 0) :
    ∃ z, L.list t g z ≠ 0 ∧ Z.label z a = y := by
  rw [L.symbols_eq_push_list ha] at hy
  exact exists_of_push_ne_zero hy

/-! ## The coordinates at which nothing cancels (Lemma 6.4) -/

/-- The largest number `s` of symbols at a coordinate. -/
def size : ℕ := Finset.univ.sup fun g => hammingNorm (L.symbols g)

/-- The set `O` of the coordinates with the full number `s` of symbols. -/
def full : Set (G F ν) := {g | hammingNorm (L.symbols g) = L.size}

theorem symbols_le_size (g : G F ν) : hammingNorm (L.symbols g) ≤ L.size :=
  Finset.le_sup (f := fun g => hammingNorm (L.symbols g)) (Finset.mem_univ g)

theorem size_le : L.size ≤ D := Finset.sup_le fun g _ => (hammingNorm_push_le _ _).trans (L.short _ g)

theorem nonempty_full : L.full.Nonempty := by
  obtain ⟨g, -, largest⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty fun g => hammingNorm (L.symbols g)
  exact ⟨g, largest.symm⟩

theorem smul_mem_full (τ : Torus F) (hg : g ∈ L.full) : τ • g ∈ L.full :=
  (L.symbols_le_size _).antisymm <| calc
    L.size = hammingNorm (L.symbols (τ⁻¹ • τ • g)) := by rw [inv_smul_smul, hg]
    _ ≤ hammingNorm (L.symbols (τ • g)) := by rw [L.symbols_smul τ⁻¹]; exact hammingNorm_push_le _ _

/-- No list is longer than `s`, because at some coordinate of its window all members have different symbols. -/
theorem list_le_size (t : WindowType) (g : G F ν) : hammingNorm (L.list t g) ≤ L.size := by
  have rarely_cancel :
      ((unif (Fin 3 → F)).pr fun x => ¬(support (L.list t g)).InjOn (Z.label · (t.point g x))) ≤ D ^ 2 * (2 * δ) := by
    refine pr_not_injOn_le (by linarith [Λ.δ_pos]) ((ncard_support _).trans_le (L.short t g)) fun z hz z' hz' ne => ?_
    obtain ⟨b, hb, differ⟩ : ∃ b ∈ window t g, Z.label z b - Z.label z' b ≠ 0 := by
      simpa [Set.EqOn, sub_eq_zero] using mt (L.distinct hz hz') ne
    simpa [sub_eq_zero] using Λ.few_zeros_on_window (sub_mem (Z.label_mem z) (Z.label_mem z')) hb differ
  obtain ⟨x, -, apart⟩ := Law.exists_not_of_pr_lt_one _ (rarely_cancel.trans_lt (by linarith [L.δ_small]))
  refine le_trans ?_ (L.symbols_le_size (t.point g x))
  rw [L.symbols_eq_push_list ⟨x, rfl⟩]
  exact le_hammingNorm_push_iff.2 (not_not.1 apart)

/-- **Lemma 6.4, the last assertion.** If there are no symbols, then the word passes every check. -/
theorem explains_of_size_eq_zero (none : L.size = 0) : Explains (Z.checks K) 0 w :=
  Z.explains_checks fun t g => by
    have empty : L.list t g = 0 := by simpa [none] using L.list_le_size t g
    simpa only [empty] using L.explains t g

/-- **Lemma 6.4, the bijection.** At a coordinate in `O`, the members of a list have different symbols, -/
theorem injOn_of_mem_full (ha : a ∈ L.full ∩ window t g) : (support (L.list t g)).InjOn (Z.label · a) := by
  rw [← le_hammingNorm_push_iff, ← L.symbols_eq_push_list ha.2, ha.1]
  exact L.list_le_size t g

/-- so none of them cancels. -/
theorem symbols_ne_zero (ha : a ∈ L.full ∩ window t g) (hz : L.list t g z ≠ 0) : L.symbols a (Z.label z a) ≠ 0 := by
  rw [L.symbols_eq_push_list ha.2, push_ne_zero_iff (L.injOn_of_mem_full ha)]
  exact ⟨z, hz, rfl⟩

/-- Conversely, if a window meets `O`, then `O` contains all of its coordinates at which nothing cancels. -/
theorem mem_full_of_injOn (ha : a ∈ L.full ∩ window t g) (hb : b ∈ window t g)
    (apart : (support (L.list t g)).InjOn (Z.label · b)) : b ∈ L.full :=
  (L.symbols_le_size b).antisymm <| calc
    L.size = hammingNorm (L.symbols a) := ha.1.symm
    _ ≤ hammingNorm (L.list t g) := by rw [L.symbols_eq_push_list ha.2]; exact hammingNorm_push_le _ _
    _ ≤ hammingNorm (L.symbols b) := by rwa [L.symbols_eq_push_list hb, le_hammingNorm_push_iff]

/-- So `O` nearly fills a line through `a ∈ O`, provided that labels which differ at `a` rarely agree on the line. -/
theorem pr_notMem_full_le {line : F → G F ν} (ha : a ∈ L.full) (inside : ∀ x, line x ∈ window t a)
    (few_zeros : ∀ f ∈ Λ.twoSided ν, f a ≠ 0 → ((unif F).pr fun x => f (line x) = 0) ≤ δ) :
    ((unif F).pr fun x => line x ∉ L.full) ≤ D ^ 2 * δ := by
  have start : a ∈ L.full ∩ window t a := ⟨ha, mem_window_self ..⟩
  refine (Law.pr_mono _ fun x => mt (L.mem_full_of_injOn start (inside x))).trans ?_
  refine pr_not_injOn_le Λ.δ_pos.le ((ncard_support _).trans_le (L.short t a)) fun z hz z' hz' ne => ?_
  have differ : Z.label z a - Z.label z' a ≠ 0 := sub_ne_zero.2 (mt (L.injOn_of_mem_full start hz hz') ne)
  simpa [sub_eq_zero] using few_zeros _ (sub_mem (Z.label_mem z) (Z.label_mem z')) differ

private theorem few_zeros_on_line {f : G F ν → F} (hf : f ∈ Λ.twoSided ν) (nonzero : f g ≠ 0) (i : ZMod 3) :
    ((unif F).pr fun x => f (g * u i x) = 0) ≤ δ := by
  rw [Λ.mem_twoSided] at hf
  simpa using Λ.saturated_support (by decide) (hf 0).1 (hf 1).1 g nonzero i

/-- **Lemma 6.4.** The set `O` is saturated, -/
theorem saturated_full : Saturated (D ^ 2 * δ) L.full := fun g hg i =>
  L.pr_notMem_full_le hg (mul_step_mem_window i i g) fun _ hf nonzero => few_zeros_on_line hf nonzero i

/-- and so is `O⁻¹`. -/
theorem saturated_inv_full : Saturated (D ^ 2 * δ) {g | g⁻¹ ∈ L.full} := fun g hg i => by
  have inside (x : F) : (g * u i x)⁻¹ ∈ window (.square i i) g⁻¹ := by
    simpa only [mul_inv_rev, u_neg] using step_mul_mem_window i i g⁻¹ (-x)
  exact L.pr_notMem_full_le hg inside fun _ hf nonzero => few_zeros_on_line (Λ.inv_mem_twoSided hf) nonzero i

/-- By expansion, `O` is nearly all of `G`. -/
theorem large_full [NeZero ν] : (unif (G F ν)).pr (· ∉ L.full) ≤ 4 * (D ^ 2 * δ) :=
  L.saturated_full.large L.nonempty_full

/-! ## The windows agree on how the symbols match up -/

/-- Take a member `z` of the list of a window that contains `a` and `b`, and a member `z'` of the list of a window that
contains them too, or their conjugates. If the two have the same symbol at `a`, then they also do at `b`. -/
theorem label_eq_of_label_eq (τ : Torus F) (ha : a ∈ L.full ∩ window t g) (hb : b ∈ window t g)
    (ha' : τ • a ∈ window t' g') (hb' : τ • b ∈ window t' g') (hz : L.list t g z ≠ 0) (hz' : L.list t' g' z' ≠ 0)
    (same : Z.label z a = Z.label z' a) : Z.label z b = Z.label z' b := by
  -- The two lists show the same pairs of symbols, which form the set `S ({a, b})`.
  let pair (z : Position n) := (Z.label z a, Z.label z b)
  have same_pairs : push pair (L.list t g) = push pair (L.list t' g') :=
    Z.push_eq_of_explains (W := {a, b}) (by simp [pair, Set.EqOn])
      (L.explains_of_subset (by simp [Set.insert_subset_iff, ha.2, hb]))
      (L.explains_of_smul_mem τ (by simp [ha', hb'])) (L.short ..) (L.short ..) L.degree_large
  -- The pair of `z'` does not cancel in its own list.
  have apart : (support (L.list t' g')).InjOn pair := fun y hy y' hy' same =>
    L.injOn_of_mem_full ⟨L.smul_mem_full τ ha.1, ha'⟩ hy hy' (by simp only [Z.label_smul, (Prod.mk.inj same).1])
  have shown : push pair (L.list t g) (pair z') ≠ 0 := by
    rw [same_pairs, push_ne_zero_iff apart]
    exact ⟨z', hz', rfl⟩
  -- So it is the pair of a member of the other list, which can only be `z`.
  obtain ⟨y, hy, both⟩ := exists_of_push_ne_zero shown
  obtain ⟨at_a, at_b⟩ := Prod.mk.inj both
  rw [← L.injOn_of_mem_full ha hy hz (at_a.trans same.symm), at_b]

end LocalLists

end TestableCodes
