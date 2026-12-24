import NoAdvice.PublicKeys.Encryption
import NoAdvice.PublicKeys.Obfuscation

/-! # From scales to the security parameter

At the security parameter t the schemes use a scale m = O(log t). The input of the reductions is t in unary if the
attacker has polynomial time, and 2^t in unary if it has time 2^O(t). In both cases t itself is findable, so what no
algorithm can find does not happen at all for large t. -/

noncomputable section
set_option synthInstance.maxSize 8192
namespace NoAdvice
open Pke Pke.Keys Unif Filter
open scoped ContextFirst Fast

/-- The scale for the size N. -/
def scaleFor (s N : ℕ) : ℕ := s * (Nat.log 2 N + 1)

theorem scaleFor_mono (s : ℕ) {N N' : ℕ} (le : N ≤ N') : scaleFor s N ≤ scaleFor s N' :=
  Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right le))

theorem le_scaleFor {s : ℕ} (pos : 0 < s) (N : ℕ) : N ≤ 2 ^ scaleFor s N :=
  (Nat.lt_pow_succ_log_self one_lt_two N).le.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ pos))

theorem ptree_scaleFor {α : Type} {e : α → Unif.Tree} {N : α → ℕ} (s : ℕ) (hN : PTime e N) :
    PTree e fun a => budget id (scaleFor s (N a)) := by
  have log := ptree_budget_log.pull N hN
  have twice : PTime e fun a => 2 ^ (Nat.log 2 (N a) + 1) :=
    PTime.mulNat (m := fun a => 2 ^ Nat.log 2 (N a)) log.snd (.const 2)
  exact PTime.pair (by ptime) (twice.two_pow_mul s)

/-- **The circuits that an attacker writes are findable,** so it cannot tell their obfuscations apart. -/
theorem HidesCircuits.negligible_advantage {α : Type} [HasInput α] {e : α → Unif.Tree} {l t r b T : α → ℕ}
    {O : ∀ a, Obf (l a) (t a) (r a) (b a)} (h : HidesCircuits e O) (c : ∀ a, V (T a) → F2 → Desc (l a) (t a))
    (guess : ∀ a, V (T a) × V (b a) → F2) (hc : PTime (ext e fun a => V (T a)) fun p => c p.1 p.2)
    (hguess : PTime (ext e fun a => V (T a) × V (b a)) fun p => guess p.1 p.2) (hT : PTime e T) :
    Negligible e fun a => |obfuscationGame (O a) (c a) (guess a) 0 - obfuscationGame (O a) (c a) (guess a) 1| := by
  classical
  let legal (p : Σ a, V (T a)) := SameFunction _ _ (c p.1 p.2 0) (c p.1 p.2 1)
  let accepts (p : Σ a, V (T a)) (i : F2) : ℝ :=
    (law fun ρ => (O p.1).obf (c p.1 p.2 i, ρ)).pr fun y => guess p.1 (p.2, y) = 1
  -- For fixed coins, the second stage is a test.
  have tested := (Secure.pull (e' := sub (ext e fun a => V (T a)) legal) h
    fun p => ⟨⟨p.1.1, c p.1.1 p.1.2 0, c p.1.1 p.1.2 1⟩, p.2⟩).test fun p y => guess p.1.1 (p.1.2, y) = 1
  refine ((Negligible.or_zero (c := legal) (f := fun p => |accepts p 0 - accepts p 1|) tested).ex (by ptime)
    fun _ => by split_ifs; exacts [close_one _ _ _, zero_le_one]).mono fun a => ?_
  rw [obfuscationGame, obfuscationGame, pr_unif_prod, pr_unif_prod]
  refine Law.abs_ex_sub_le _ fun coins => ?_
  by_cases ok : SameFunction _ _ (c a coins 0) (c a coins 1)
  · simp only [legal, ok, true_and, ite_true]
    exact le_rfl
  · simp [legal, ok]

variable [HasInput ℕ] (long : ∀ t : ℕ, t ≤ (input t).size)
include long

theorem eventually_of_findable {P : ℕ → Prop} (h : ∀ᶠ t in findable input, P t) : ∀ᶠ t in atTop, P t := by
  classical
  obtain ⟨N, small⟩ := eventually_findable.1 h ⟨fun _ => Unit, fun i _ => i, .const Unit, ptree_ext⟩ _ (.const 2)
  filter_upwards [eventually_ge_atTop N] with t large
  by_contra bad
  have := small (input t) (large.trans (long t))
  norm_num [Law.pr_eq, show Violates input P (input t) (input t) from ⟨t, rfl, rfl, bad⟩] at this

/-- A negligible quantity is below 1/S for large t, if the input allows time for S steps. -/
theorem Negligible.le_one_div {f : ℕ → ℝ} (h : Negligible input f) {S : ℕ → ℕ} (hS : PTime input S)
    (pos : ∀ t, 0 < t → 0 < S t) : ∀ᶠ t in atTop, f t ≤ 1 / S t := by
  filter_upwards [eventually_of_findable long (h.eventually_le (pbound_withInput hS.pbound)), eventually_gt_atTop 0]
    with t le large using (le_div_iff₀' (Nat.cast_pos.2 (pos t large))).2 le

variable {Hyp : Assumption} {s : ℕ} {S : ℕ → ℕ → ℕ} (ht : PTime input fun t : ℕ => t) (one : 0 < s)
  (hS : ∀ j, PTime input (S j)) (pos : ∀ j t, 0 < t → 0 < S j t)
  (hyp : ∀ {γ : Type} [HasInput γ] {e : γ → Unif.Tree} (t m : γ → ℕ), (∀ x, input x = input (t x)) →
    (PTree e fun x => budget id (m x)) → (∀ x, scaleFor s (t x) ≤ m x) → Hyp e m)
include ht one hS pos hyp

/-- **Encryption at every security parameter t.** We take the encapsulation at a scale O(log t), with tags of t²
bits. -/
theorem GivesEncapsulation.encryptionExists (h : GivesEncapsulation Hyp)
    (tags : Negligible input fun t : ℕ => 1 / 2 ^ t ^ 2) : EncryptionExists S := by
  obtain ⟨w, B, E, hw, hB, runs, works⟩ := h
  let φ (t : ℕ) : Σ _ : ℕ, ℕ × ℕ := ⟨scaleFor s (t + t ^ 2), t, t ^ 2⟩
  have hJ : PTime (enc : ℕ → Unif.Tree) fun t => t ^ 2 := by ptime
  have hφ : PTree enc fun t => ext (budget id) _ (φ t) := (ptree_scaleFor s (by ptime)).node (PTime.self.pair hJ)
  have hφ' := hφ.pull _ ht
  replace works := works φ hφ' (fun _ => le_scaleFor one _)
    (hyp (fun t => t) _ (fun _ => rfl) hφ'.fst fun _ => scaleFor_mono s (Nat.le_add_right ..))
  refine ⟨_, _, _, _, fun t => Encryption.scheme (E (φ t)),
    Encryption.scheme_runs (runs.pull φ hφ) (hw.pull φ hφ) (hB.pull φ hφ) hJ .self,
    fun j => ⟨?_, fun A first second => ?_⟩⟩
  · exact (works.correct.le_one_div long (hS j) (pos j)).mono fun t => (Encryption.errors_le (E (φ t))).trans
  · exact (Encryption.negligible_advantage (A := A) (runs.pull φ hφ') (hw.pull φ hφ') (hB.pull φ hφ') hφ'.snd.snd ht
      (first.pull (fun t => t) ht) (second.pull (fun t => t) ht) works (hS j) tags).le_one_div long (hS j) (pos j)

/-- **Obfuscation at every security parameter t.** We take the obfuscator at a scale O(log (l + t)). What the attacker
is given may be arbitrary, if the reduction has the time to list all the possibilities. -/
theorem GivesObfuscator.obfuscatorExists (h : GivesObfuscator Hyp) {inputs : ℕ → ℕ → ℕ}
    (hl : ∀ i, PTime input (inputs i)) (steps : ∀ i, PBound input fun t => 2 ^ inputs i t)
    {Given : ℕ × ℕ → Type} [∀ a, Coded (Given a)] [∀ a, Finite (Given a)]
    (few : ∀ i, Listed (ext input fun t => Fin (inputs i t + 1)) fun p => Given (p.2, p.1)) :
    ObfuscatorExists Given inputs S := by
  obtain ⟨r, b, O, runs, ⟨m₀, errors⟩, hides⟩ := h
  let φ (z : ℕ × ℕ) : Σ _ : ℕ, ℕ × ℕ := ⟨scaleFor s (z.1 + z.2), z⟩
  have hφ : PTree enc fun z => ext (budget id) _ (φ z) :=
    (ptree_scaleFor s (PTime.self.fst.addNat PTime.self.snd)).node .self
  have fits (z) : (φ z).2.1 + (φ z).2.2 ≤ 2 ^ (φ z).1 := le_scaleFor one _
  refine ⟨_, _, fun z => O (φ z), runs.pull φ hφ, ?_, fun i j c guess hc hguess => ?_⟩
  · filter_upwards [eventually_ge_atTop (2 ^ m₀)] with t large l
    have size : t ≤ 2 ^ (φ (l, t)).1 := (Nat.le_add_left ..).trans (fits (l, t))
    exact (errors (φ (l, t)) ((Nat.pow_le_pow_iff_right one_lt_two).1 (large.trans size)) (fits _)).trans
      (one_div_pow_le_one_div_pow_of_le one_le_two size)
  -- The number l of inputs is one of few, so it is findable.
  let shape (p : Σ t, Fin (inputs i t + 1)) : ℕ × ℕ := (p.2, p.1)
  have code : PTree (ext input fun t => Fin (inputs i t + 1)) fun p => enc (shape p) :=
    (PTime.var (ι := fun t => Fin (inputs i t + 1))).finVal.pair ht.weaken
  -- So is what the attacker is given.
  let e := ext (ext input fun t => Fin (inputs i t + 1)) fun p => Given (shape p)
  have code' : PTree e fun q => enc (shape q.1) := code.pull _ ptree_ext
  have hψ : PTree e fun q => ext (budget id) _ (φ (shape q.1)) := hφ.pull _ code'
  have hidden : HidesCircuits e fun q => O (φ (shape q.1)) := hides _ hψ (fun _ => fits _)
    (((steps i).pull _ (ptree_ext.pull _ ptree_ext)).two_pow_of_le fun q => Nat.le_of_lt_succ q.1.2.2)
    (hyp (·.1.1) _ (fun _ => rfl) hψ.fst fun _ => scaleFor_mono s (Nat.le_add_left ..))
  have first : PTime (ext e fun q => V (S j q.1.1)) fun z => c (shape z.1.1) (z.1.2, z.2) :=
    hc.pull (fun z : Σ q : Σ p, Given (shape p), V (S j q.1.1) => ⟨shape z.1.1, z.1.2, z.2⟩)
      ((code'.pull _ ptree_ext).node (PTree.self.fst.snd.node PTree.self.snd))
  have second : PTime (ext e fun q => V (S j q.1.1) × V (b (φ (shape q.1))))
      fun z => guess (shape z.1.1) ((z.1.2, z.2.1), z.2.2) :=
    hguess.pull (fun z : Σ q : Σ p, Given (shape p), V (S j q.1.1) × V (b (φ (shape q.1))) =>
      ⟨shape z.1.1, (z.1.2, z.2.1), z.2.2⟩)
      ((code'.pull _ ptree_ext).node ((PTree.self.fst.snd.node PTree.self.snd.fst).node PTree.self.snd.snd))
  have small := HidesCircuits.negligible_advantage hidden (fun q coins => c (shape q.1) (q.2, coins))
    (fun q x => guess (shape q.1) ((q.2, x.1), x.2)) first second (hS j).weaken.weaken
  have each := eventually_listed (small.eventually_le (pbound_withInput (hS j).weaken.weaken.pbound))
    ((few i).pull id ptree_withInput)
  have all := eventually_listed each
    (.fin ((hl i).succ.pull (fun t => t) ptree_withInput))
  filter_upwards [eventually_of_findable long all, eventually_gt_atTop 0] with t le large l short given
  exact (le_div_iff₀' (Nat.cast_pos.2 (pos j t large))).2 (le ⟨l, Nat.lt_succ_of_le short⟩ given)

end NoAdvice
