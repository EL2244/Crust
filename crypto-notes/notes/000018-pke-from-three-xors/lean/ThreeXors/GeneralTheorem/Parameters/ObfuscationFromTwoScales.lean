import ThreeXors.Background.Arithmetic.SubexponentialSize
import ThreeXors.PublicKeys.Obfuscation.ObfuscatorFromBiasedEncodings

/-! # Obfuscation from two scales

This is part (b) of Theorem 29.11, in the form that the main theorem uses. Theorem 14.3 gives an obfuscator for each
public string that passes the test, and this string becomes a part of the common random string. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.Schemes
open Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Unif

/-- Losing a factor of at most 2^x in the advantage lowers the level by at most x. -/
theorem loss_lv {Z x β L : ℕ} (hZ : Z ≤ 2 ^ x) (le : β + x ≤ L) : (Z : ℝ) * lv L ≤ lv β := by
  refine mul_one_div_le_one_div (Nat.two_pow_pos β) ?_
  exact_mod_cast (Nat.mul_le_mul_right _ hZ).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by omega)))

/-- Three events of probability 2^-J have probability at most 2^-(J - 2) together. -/
theorem three_le {J x : ℕ} (le : x + 2 ≤ J) : (1 : ℝ) / 2 ^ J + 1 / 2 ^ J + 1 / 2 ^ J ≤ lv x := by
  have a : ((4 : ℕ) : ℝ) * lv J ≤ lv x := loss_lv (x := 2) le_rfl le
  have b : lv J = 1 / 2 ^ J := by unfold lv; push_cast; rfl
  have c : (0 : ℝ) ≤ 1 / 2 ^ J := by positivity
  rw [b] at a
  push_cast at a
  linarith

/-- Theorem 14.3 for an encoding X and a generator G that are drawn from a public string. There are polynomial-time
obfuscators for every index and every size t, and an exponent i with the following property. If X saves the i-th power
of t and of the size of the short code, and X and G are secure at a level above β + i n, then almost every string gives
a perfectly correct obfuscator with advantage 2^(t - β) against size 2^β. -/
theorem family {γ : Type} {e : γ → Unif.Tree} {n p J w : γ → ℕ} {Q : (Σ a, V (w a)) → Prop}
    {n₁ n₂ d σ N c : {x // Q x} → ℕ} {Ω K K' A R : Spaces {x // Q x}}
    {X : ∀ x, SeededTables (V (n₁ x)) (V (n₂ x)) (Ω.1 x) (K.1 x) (K'.1 x) (A.1 x) (R.1 x) (d x)}
    {G : ∀ x, V (N x) → V (N x) × F2} {small : {x // Q x} → Unif.Tree} (k : ℕ) (hw : PTime e w)
    (hn : PTime e fun a => 2 ^ n a) (hQ : PDec (ext e fun a => V (w a)) Q)
    (tables : UTables (sub (ext e fun a => V (w a)) Q) X σ) (le : PTree (sub (ext e fun a => V (w a)) Q) small)
    (rows : PTime small n₁) (cols : PTime small n₂) (scale : PTime small fun x => n x.1.1)
    (hp : PTime small fun x => 2 ^ p x.1.1) (hJ : PTime small fun x => J x.1.1) (step : UStep small G c) :
    ∃ i, ExistsUPub (fun a : γ × ℕ => Unif.Tree.node (e a.1) (Coded.enc a.2)) (fun a => a.2) (fun a => a.2)
      fun a _ _ _ O =>
      ∀ ℓ L β, (Rare (J a.1) fun y : V (w a.1) => ¬Q ⟨a.1, y⟩) → β + i * n a.1 + 1 ≤ L →
      (∀ y (h : Q ⟨a.1, y⟩), let x : {x // Q x} := ⟨⟨a.1, y⟩, h⟩
        (ext e (fun a => V (w a)) ⟨a.1, y⟩).size + (2 * a.2 + 3) ≤ 2 ^ (k * n a.1) ∧
        ((small x).size + (2 * a.2 + 3)) ^ i ≤ 2 ^ ℓ ∧
        (X x).Correct (2 ^ p a.1) (1 / 2 ^ p a.1) ∧ 0 < σ x ∧
        σ x * (len (Cellwise (V (n₁ x)) (V (n₂ x)) (Ω.1 x)) + len (R.1 x) + d x) * 2 ^ ℓ ≤ 2 ^ (n₁ x + n₂ x) ∧
        (X x).Secure (2 ^ L) (lv L) ∧ Pseudorandom (2 ^ L) (lv L) (G x)) →
      Good O (2 ^ β) (2 ^ a.2 * lv β) (1 / 2 ^ J a.1 + 1 / 2 ^ J a.1 + 1 / 2 ^ J a.1) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- Add the size t to the index, and to both the code and the short code.
  let e' (a : γ × ℕ) : Unif.Tree := .node (e a.1) (Coded.enc a.2)
  have first : PTree e' fun a => e a.1 := PTree.self.fst
  have ht : PTime e' fun a => a.2 := PTree.self.snd
  let Q' (x : Σ a : γ × ℕ, V (w a.1)) : Prop := Q ⟨x.1.1, x.2⟩
  have drop : PTree (ext e' fun a => V (w a.1)) fun x => ext e (fun a => V (w a)) ⟨x.1.1, x.2⟩ :=
    first.ext_map fun a => V (w a)
  have hQ' : PDec (ext e' fun a => V (w a.1)) Q' := hQ.pull _ drop
  let ψ (x : {x // Q' x}) : {x // Q x} := ⟨⟨x.1.1.1, x.1.2⟩, x.2⟩
  have hψ : PTree (sub (ext e' fun a => V (w a.1)) Q') fun x => sub (ext e fun a => V (w a)) Q (ψ x) :=
    drop.pull _ ptree_sub
  let small' (x : {x // Q' x}) : Unif.Tree := .node (small (ψ x)) (Coded.enc x.1.1.2)
  have ht' : PTime (ext e' fun a => V (w a.1)) fun x => x.1.2 := ht.weaken
  have le' : PTree (sub (ext e' fun a => V (w a.1)) Q') small' := PTree.node (le.pull ψ hψ) ht'.restrict
  have less : PTree small' fun x => small (ψ x) := PTree.self.fst
  have hs : PTime small' fun x => x.1.1.2 := PTree.self.snd
  -- O₁ is the obfuscator of Theorem 14.3, for the strings that pass the test.
  obtain ⟨Z₀, ⟨k₀, hk₀⟩, obf⟩ :=
    obfuscation_of_biased_tables le' (tables.pull ψ hψ) (rows.pull ψ less) (cols.pull ψ less) (step.pull ψ less)
      (hp.pull ψ less) (hJ.pull ψ less) hs hs
  have budget : PTime (sub (ext e' fun a => V (w a.1)) Q') fun x => 2 ^ n x.1.1.1 := (hn.pull _ first).weaken.restrict
  obtain ⟨Y, Z, ⟨i, hi⟩, ⟨k₁, hk₁⟩, ω₁, ρ₁, c₁, O₁, hO₁, system⟩ := obf (m := fun x => k * k₀ * n x.1.1.1 + 1)
    ((PTime.const (k * k₀)).mulNat (scale.pull ψ less)).succ
    (((budget.two_pow_mul (k * k₀)).pbound.mul (.const 2)).of_le fun x => (pow_succ ..).le)
  -- O₂ extends it to all strings, and O₃ reads the string as a part of its common random string.
  obtain ⟨ω₂, ρ₂, c₂, O₂, hO₂, extended⟩ := UPub.exists_extend hQ' ht' ht' hO₁
  obtain ⟨ω₃, ρ₃, c₃, O₃, hO₃, drawn⟩ := UPub.exists_draw (.cube (hw.pull _ first)) ht ht hO₂
  refine ⟨i + k * k₁, ω₃, ρ₃, c₃, O₃, hO₃, fun a ℓ L β rare level all => ?_⟩
  -- It suffices to treat each string y that passes the test.
  refine drawn a _ _ _ _ (by positivity) (le_trans (Law.pr_mono _ fun y => mt fun pass => ?_) rare)
  obtain ⟨big, few, correct, point, cells, secure, safe⟩ := all y pass
  -- The loss Z of the reduction is 2^O(n).
  have size : (sub (ext e' fun a => V (w a.1)) Q' ⟨⟨a, y⟩, pass⟩).size + 1 ≤ 2 ^ (k * n a.1) := by
    refine le_trans (le_of_eq ?_) big
    simp only [sub, ext, e', Tree.size, size_enc_nat]
    omega
  have size' : (small' ⟨⟨a, y⟩, pass⟩).size + 1 = (small ⟨⟨a.1, y⟩, pass⟩).size + (2 * a.2 + 3) := by
    simp only [small', ψ, Tree.size, size_enc_nat]
    omega
  have bound {x j : ℕ} (h : x ≤ ((sub (ext e' fun a => V (w a.1)) Q' ⟨⟨a, y⟩, pass⟩).size + 1) ^ j) :
      x ≤ 2 ^ (k * j * n a.1) :=
    h.trans ((Nat.pow_le_pow_left size j).trans (le_of_eq (by rw [← pow_mul, mul_right_comm])))
  have hZ := bound (hk₁ ⟨⟨a, y⟩, pass⟩)
  -- The encoding saves enough for Theorem 14.3, and the level L leaves room for the loss.
  have factor : Y ⟨⟨a, y⟩, pass⟩ ≤ 2 ^ ℓ := by
    refine (hi _).trans (le_trans ?_ few)
    rw [size']
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)
  rw [add_mul] at level
  have room : (2 ^ β + 1) * Z ⟨⟨a, y⟩, pass⟩ ≤ 2 ^ L := by
    have := Nat.two_pow_pos β
    refine (Nat.mul_le_mul (show _ ≤ 2 ^ (β + 1) by rw [pow_succ]; omega) hZ).trans
      ((pow_add ..).ge.trans (pow (by omega)))
  have fine := system ⟨⟨a, y⟩, pass⟩ (Nat.two_pow_pos _) (by simpa using correct) point
    ((bound (hk₀ _)).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
    (le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ factor) cells) (2 ^ L) (2 ^ β) _ secure safe room
  exact extended ⟨a, y⟩ pass _ _ _
    (fine.mono le_rfl (mul_le_mul_of_nonneg_left (loss_lv hZ (by omega)) (by positivity)) le_rfl)

/-- Choose the constants so that the saving and the level are large enough for the exponent i of `family`. -/
theorem engineObf (P : AtTwoScales) : ThreeObjectsGive ObfuscatorAt := by
  obtain ⟨E, hE, γ, e, n, p, ℓ, J, L, w, ok, Q, n₁, n₂, d, σ, N, c, Ω, K, K', A, R, X, G, small, k,
    ⟨hw, hn, hQ, tables, le, rows, cols, scale, hp, hJ, step⟩, rare, good, choice⟩ := P
  -- Take the obfuscators of `family` at the indices φ m.
  obtain ⟨i, ω, ρ, b, O, hO, fam⟩ := family k hw hn hQ tables le rows cols scale hp hJ step
  refine ⟨E, hE, fun x => ?_⟩
  obtain ⟨j₀, choice⟩ := choice (i + 1) x
  refine ⟨j₀, fun j hj g g2 gg => ?_⟩
  obtain ⟨C, Y, f, m₀, φ, hC, hY, hφ, choice⟩ := choice j hj g g2 gg
  have tree : PTree (fun a : ℕ × ℕ => Unif.Tree.node (budget id a.1) (Coded.enc a.2))
      fun a => Unif.Tree.node (e (φ a.1)) (Coded.enc a.2) :=
    PTree.node (hφ.pull Prod.fst PTree.self.fst) PTree.self.snd
  refine ⟨C, Y, ⟨_, _, _, fun a => O (φ a.1, a.2), hO.pull (fun a : ℕ × ℕ => (φ a.1, a.2)) tree⟩, f, m₀ + 1, hC, hY,
    fun m hm β hβ hyp t ht => ?_⟩
  -- Fix a scale m and a level β at which the three objects exist. The size t ≤ 2^m adds little to the codes.
  obtain ⟨hJ', mn, big, few, lev⟩ := choice m (by omega)
  obtain ⟨fine, lev⟩ := lev β hβ hyp
  have pos := Nat.two_pow_pos m
  have eight : 2 * t + 3 ≤ 2 ^ (m + 3) := by rw [pow_add]; omega
  have level : β + i * n (φ m) + 1 ≤ L (φ m) := by
    have : (i + 1) * (β + n (φ m)) = i * β + i * n (φ m) + β + n (φ m) := by ring
    omega
  refine (fam (φ m, t) (ℓ (φ m)) (L (φ m)) β (rare _) level fun y h => ?_).mono le_rfl le_rfl
    (three_le (show 2 ^ m + 2 ≤ J (φ m) by omega))
  obtain ⟨correct, point, cells, secure⟩ := good ⟨⟨φ m, y⟩, h⟩
  refine ⟨le_trans (Nat.add_le_add_left eight _) (big y), le_trans ?_ (few y h), correct, point, cells, secure fine⟩
  exact (Nat.pow_le_pow_left (Nat.add_le_add_left eight _) i).trans
    (Nat.pow_le_pow_right (Nat.add_pos_right _ (Nat.two_pow_pos _)) (Nat.le_succ i))

end Pke.Schemes
