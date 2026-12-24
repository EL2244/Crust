import ThreeXors.GeneralTheorem.ExplicitTree.GeneratorsWithLongSeeds
import ThreeXors.GeneralTheorem.Parameters.PairingTwoScales

/-! # An encoding at the scale U m and a generator at the scale m

The obfuscated programs contain seeds of the generator, and compression has to save a large power of their size. So the
generator is taken from a scale that is U times smaller. This is the first half of the proof of Theorem 29.11. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Notions Pke.Keys Pke.IndependentFactors Unif Pke.WeakPrfs.Lin Pke.Schemes

/-- The bound on Y in the proof of Theorem 29.11. At the larger scale y, the short code holds the numbers n, 2^p, a and
b and the generator's code of size T. Its power `kk` is at most the saving 2^ℓ, where p = P y and ℓ = Λ y. -/
theorem pow_short_code_le_saving {n P y k kk T m Λ a b : ℕ} (hn : n ≤ y * y) (ab : a + b ≤ n) (hT : T ≤ 2 ^ (2 * y * k))
    (my : m + 4 ≤ y) (ratio : kk * (2 * k + 3) * (P + 1) ≤ Λ) :
    (2 * n + 2 * 2 ^ (P * y) + 2 * a + 2 * b + T + 8 + 2 ^ (m + 4)) ^ kk ≤ 2 ^ (Λ * y) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨x, hx⟩ : ∃ x, x = P * y + 2 * y * k + (y + y) := ⟨_, rfl⟩
  have q₁ : n ≤ 2 ^ x :=
    hn.trans ((Nat.mul_le_mul y.lt_two_pow_self.le y.lt_two_pow_self.le).trans ((pow_add ..).ge.trans (pow (by omega))))
  have q₂ := pow (show P * y ≤ x by omega)
  have q₃ := pow (show 2 * y * k ≤ x by omega)
  have q₄ := pow (show m + 4 ≤ x by omega)
  have q₅ := Nat.two_pow_pos x
  refine (pow_le_pow_mul (u := 2) (k := x + 4) (by rw [pow_add _ x 4]; omega) kk).trans
    (pow (le_trans ?_ (Nat.mul_le_mul_right _ ratio)))
  rw [show kk * (2 * k + 3) * (P + 1) * y = (P * y + 2 * y * k + 3 * y + (2 * k + 2) * (P * y)) * kk by ring]
  exact Nat.mul_le_mul_right _ (by omega)

/-- A polynomial in the sizes s and s' of the codes at the two scales is at most 2^O(n), where the larger scale has n
coordinates. -/
theorem pow_joint_code_le {s s' n n' m k : ℕ} (h : s + 1 ≤ 2 ^ (n + 3)) (h' : s' + 1 ≤ 2 ^ (n' + 3)) (le : n' ≤ n)
    (hm : m + 4 ≤ n) : (s + s' + 1 + 1) ^ k + 2 ^ (m + 4) ≤ 2 ^ ((2 * k + 2) * n) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have q₁ := pow (show n' + 3 ≤ n + 3 by omega)
  have q₂ := pow (show n + 3 + 1 ≤ 2 * n by omega)
  rw [pow_succ] at q₂
  have q₃ := pow_le_pow_mul (show s + s' + 1 + 1 ≤ 2 ^ (2 * n) by omega) k
  have q₄ := pow (show 2 * n * k ≤ 2 * n * k + n by omega)
  have q₅ := pow (show m + 4 ≤ 2 * n * k + n by omega)
  have q₆ := pow (show 2 * n * k + n + 1 ≤ (2 * k + 2) * n by
    have : (2 * k + 2) * n = 2 * n * k + 2 * n := by ring
    omega)
  rw [pow_succ] at q₆
  omega

/-- The larger scale U m dominates the other numbers of an index, and has at most (U m)² coordinates. Compare (29.2). -/
theorem larger_scale_bounds {c₀ W j m : ℕ} (l : Generic.Large Sig.ka c₀) (h : Generic.Setting c₀ W j) (hm : c₀ ≤ m) :
    m + 4 ≤ U j * m ∧ U j * m ≤ U j * (U j * m) ∧ U j * (U j * m) ≤ U j * m * (U j * m) ∧ 2 ^ m + 9 ≤ 2 ^ (U j * m) ∧
      (Coded.enc (W, 2 ^ j) : Unif.Tree).size ≤ 2 ^ (U j * m) := by
  have a := two_pow_le_U h
  have b := setting_depth_le l h
  have c := l.2.1
  have d : U j * 256 ≤ U j * m := Nat.mul_le_mul_left _ (by omega)
  have f : 2 * m ≤ U j * m := Nat.mul_le_mul_right _ (by omega)
  have g := Nat.pow_le_pow_right two_pos (show m + 4 ≤ U j * m by omega)
  have p := Nat.two_pow_pos m
  have q := (U j * m).lt_two_pow_self
  rw [pow_add] at g
  refine ⟨by omega, Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul_right _ (by omega), by omega, ?_⟩
  show (Coded.enc W).size + (Coded.enc (2 ^ j)).size + 1 ≤ _
  rw [size_enc_nat, size_enc_nat]
  omega

/-- The two objects are drawn from the two parts of one public string. As the level we take the best one for which the
hypothesis holds at both scales. The code omits the level, so the algorithms need not know it. -/
theorem pairSt (H : OneScaleForAllSettings) : TwoScalesForAllSettings := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨α, par, z, J, n, p, ℓ, L, ok, F, tabs, gens, sc⟩ := H
  obtain ⟨w₁, Q₁, n₁, n₂, d, σ, Ω, K, K', A, R, X, hw₁, hp, hQ₁, tables, rare₁, good₁⟩ := tabs
  have hJ : PTime (code par z J n) J := PTree.self.snd.snd.fst
  obtain ⟨w₂, Q₂, N, c, G, bd, hw₂, hQ₂, progs, rare₂, bounded, good₂⟩ := gens_long gens hJ
  have hn2 : PTime (code par z J n) fun a => 2 ^ n a := PTree.self.snd.snd.snd
  have hn : PTime (code par z J n) n := hn2.log2.congr fun _ => Nat.log2_two_pow.symm
  have cs := @size_of_code_le α par z J n
  have ce (a) : code par z J n a = .node (par a) (Coded.enc (z a, J a, 2 ^ n a)) := rfl
  clear gens
  generalize code par z J n = e₀ at *
  -- An index is a pair of indices with the same J and L: the first for the encoding, the second for the generator.
  let γ := {q : α × α // J q.1 = J q.2 ∧ 0 < J q.2 ∧ L q.1 = L q.2}
  let e (q : γ) : Unif.Tree := .node (e₀ q.1.1) (e₀ q.1.2)
  have one : PTree e fun q => e₀ q.1.1 := PTree.self.fst
  have two : PTree e fun q => e₀ q.1.2 := PTree.self.snd
  have hw₁' : PTime e fun q => w₁ q.1.1 := hw₁.pull _ one
  have hw₂' : PTime e fun q => w₂ q.1.2 := hw₂.pull _ two
  have hw := hw₁'.addNat hw₂'
  -- The left part of the public string serves the encoding, and the right part the generator.
  let Q (a : Σ q : γ, V (w₁ q.1.1 + w₂ q.1.2)) := Q₁ ⟨a.1.1.1, left a.2⟩ ∧ Q₂ ⟨a.1.1.2, right a.2⟩
  have first : PTree (ext e fun q => V (w₁ q.1.1 + w₂ q.1.2)) fun a =>
    ext e₀ (fun a => V (w₁ a)) ⟨a.1.1.1, left a.2⟩ := (one.pull _ ptree_ext).node (show PTime _ _ by ptime)
  have second : PTree (ext e fun q => V (w₁ q.1.1 + w₂ q.1.2)) fun a =>
    ext e₀ (fun a => V (w₂ a)) ⟨a.1.1.2, right a.2⟩ := (two.pull _ ptree_ext).node (show PTime _ _ by ptime)
  have hQ : PDec _ Q := (hQ₁.pull _ first).and (hQ₂.pull _ second)
  let t (a : {a // Q a}) : {a // Q₁ a} := ⟨_, a.2.1⟩
  let s (a : {a // Q a}) : {a // Q₂ a} := ⟨_, a.2.2⟩
  replace tables := tables.pull (e' := sub (ext e fun q => V (w₁ q.1.1 + w₂ q.1.2)) Q) t (first.pull _ ptree_sub)
  -- The short code holds four numbers of the encoding, and the code and the public string of the generator.
  let small (a : {a // Q a}) : Unif.Tree :=
    .node (Coded.enc (n a.1.1.1.1, 2 ^ p a.1.1.1.1, n₁ (t a), n₂ (t a))) (ext e₀ (fun a => V (w₂ a)) (s a).1)
  have nums : PTime small fun a => (n a.1.1.1.1, 2 ^ p a.1.1.1.1, n₁ (t a), n₂ (t a)) := PTree.self.fst
  have low : PTree small fun a => e₀ a.1.1.1.2 := PTree.self.snd.fst
  have down : PTree (sub (ext e fun q => V (w₁ q.1.1 + w₂ q.1.2)) Q) fun a => e₀ a.1.1.1.1 :=
    (one.pull _ ptree_ext).pull _ ptree_sub
  have le : PTree (sub (ext e fun q => V (w₁ q.1.1 + w₂ q.1.2)) Q) small := PTree.node
    ((hn.pull _ down).pair ((hp.pull _ down).pair (tables.rows.pair tables.cols))) (second.pull _ ptree_sub)
  replace progs := progs.pull (e' := small) s PTree.self.snd
  -- With their public strings, the joint code and the generator's code grow by the powers k₁ and k₂.
  obtain ⟨b₁, ⟨k₁, hb₁⟩, string₁⟩ :=
    (PBound.size (e := ext e fun q => V (w₁ q.1.1 + w₂ q.1.2))).exists_forall_le (PSpace.cube hw).bounded
  obtain ⟨b₂, ⟨k₂, hb₂⟩, string₂⟩ :=
    (PBound.size (e := ext e₀ fun a => V (w₂ a))).exists_forall_le (PSpace.cube hw₂).bounded
  refine ⟨γ, e, fun q => n q.1.1, fun q => p q.1.1, fun q => ℓ q.1.1, fun q => J q.1.2 - 1, fun q => L q.1.1,
    fun q => w₁ q.1.1 + w₂ q.1.2, fun q => ok q.1.1 ∧ ok q.1.2, Q,
    fun a => n₁ (t a), fun a => n₂ (t a), fun a => d (t a), fun a => σ (t a), fun a => N (s a), fun a => c (s a),
    pullSpaces Ω t, pullSpaces K t, pullSpaces K' t, pullSpaces A t, pullSpaces R t,
    fun a => X (t a), fun a => G (s a), small, 2 * k₁ + 2,
    ⟨hw, hn2.pull _ one, hQ, tables, le, nums.snd.snd.fst, nums.snd.snd.snd, nums.fst, nums.snd.fst,
      (hJ.pull _ low).subNat (.const 1), progs⟩, fun q => ?_, fun a => ?_, fun kk => ?_⟩
  -- The test rarely fails.
  · exact rare_halves (P := fun y => Q₁ ⟨q.1.1, y⟩) (P' := fun y => Q₂ ⟨q.1.2, y⟩)
      ((rare₁ q.1.1).of_le (by have := q.2; beta_reduce; omega))
      ((rare₂ q.1.2).of_le (by have := q.2; beta_reduce; omega))
  -- Correctness, compression and security are inherited.
  · obtain ⟨-, correct, cost_pos, saves, secure⟩ := good₁ (t a)
    refine ⟨(Nat.sub_le ..).trans (good₂ (s a)).1, correct, cost_pos, saves, fun h => ⟨secure h.1, ?_⟩⟩
    have eq : L a.1.1.1.1 ≤ L a.1.1.1.2 := a.1.1.2.2.2.le
    exact ((good₂ (s a)).2 h.2).mono (pow eq) (lv_le eq)
  -- The constants. For security at level β, both objects have to be secure at the level `lev i β`.
  obtain ⟨c₀, large, sc⟩ := sc (kk * (2 * k₂ + 3))
  choose P Λ ratio sc using fun i : {i // Ok c₀ i} => sc i.1.1 i.1.2.1 i.2.1
  have facts (i : {i // Ok c₀ i}) := larger_scale_bounds large i.2.1 i.2.2
  have tp (i : ℕ × ℕ × ℕ) : U i.2.1 * (U i.2.1 * i.2.2) = top i := by rw [top, sq, mul_assoc]
  obtain ⟨lev, hlev⟩ : ∃ lev : ℕ × ℕ × ℕ → ℕ → ℕ, ∀ i β, kk * (β + top i) + β + F * top i = lev i β :=
    ⟨_, fun _ _ => rfl⟩
  have room (i β) : F * lev i β ≤ F * (kk + 1 + F) * (β + top i) := by
    rw [mul_assoc, ← hlev, add_mul, add_mul, one_mul, mul_add F β]
    exact Nat.mul_le_mul_left _ (by omega)
  have high (i : {i // Ok c₀ i}) (β) : F * (U i.1.2.1 * (U i.1.2.1 * i.1.2.2)) ≤ lev i β := by rw [tp, ← hlev]; omega
  have high' (i : {i // Ok c₀ i}) (β) := (Nat.mul_le_mul_left F (facts i).2.1).trans (high i β)
  -- Take the best β for which the hypothesis holds, below the bound `bd` on the levels of the generator.
  choose best hbest using fun i : {i // Ok c₀ i} => Alt.best (fun β => Both i.1 (F * (kk + 1 + F) * (β + top i.1)))
    (bd (.node (Coded.enc (i.1.1, 2 ^ i.1.2.1)) (Coded.enc (i.1.2.2, 2 ^ i.1.2.2 + 9, 2 ^ (U i.1.2.1 * i.1.2.2)))))
  -- The indices φ₁ at the scale U m and φ₂ at the scale m. Primed names refer to the latter.
  choose φ₁ par_eq z_eq J_eq n_eq p_eq ℓ_eq L_eq ok_of using fun i : {i // Ok c₀ i} =>
    sc i (U i.1.2.1 * i.1.2.2) (le_trans i.2.2 (le_trans (Nat.le_add_right ..) (facts i).1)) (2 ^ i.1.2.2 + 9)
      (lev i (best i))
  choose φ₂ par_eq' z_eq' J_eq' n_eq' p_eq' ℓ_eq' L_eq' ok_of' using fun (i : {i // Ok c₀ i}) β =>
    sc i i.1.2.2 i.2.2 (2 ^ i.1.2.2 + 9) (lev i β)
  -- Their codes are computable from (W, j, m).
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆⟩ := ptime_numbers_of_two_scales (lt_of_lt_of_le (by decide) large.2.1)
  refine ⟨c₀, F * (kk + 1 + F), fun i => ⟨(φ₁ i, φ₂ i (best i)), (J_eq i).trans (J_eq' i _).symm,
      (Nat.succ_pos _).trans_eq (J_eq' i _).symm, (L_eq i).trans (L_eq' i _).symm⟩, best, large, PTree.node
      ((PTree.node t₁ (t₃.pair ((t₄.addNat (.const 9)).pair t₆))).congr fun i => by
        rw [ce, par_eq, z_eq, J_eq, n_eq, tp])
      ((PTree.node t₁ (t₂.pair ((t₄.addNat (.const 9)).pair t₅))).congr fun i => by
        rw [ce, par_eq', z_eq', J_eq', n_eq']),
    fun i => ?_⟩
  obtain ⟨y₁, y₂, y₃, y₄, y₅⟩ := facts i
  have y₆ := pow y₂
  have short := cs (φ₁ i) (by rw [par_eq, n_eq]; omega) (by rw [z_eq, n_eq]; omega)
    (by rw [J_eq, n_eq]; omega) (by rw [n_eq]; omega)
  have short' := cs (φ₂ i (best i)) (by rw [par_eq', n_eq']; omega) (by rw [z_eq', n_eq']; omega)
    (by rw [J_eq', n_eq']; omega) (by rw [n_eq']; omega)
  refine ⟨by show _ ≤ J (φ₂ i _) - 1; rw [J_eq']; omega, (n_eq i).trans (tp _),
    ?_, fun v => ?_, fun v h => ?_, fun β hyp => ?_⟩
  · show kk * (best i + n (φ₁ i)) ≤ L (φ₁ i)
    rw [n_eq, L_eq, tp, ← hlev]
    omega
  -- The joint code has size 2^O(n).
  · refine le_trans (Nat.add_le_add_right ((string₁ _).trans (hb₁ _)) _) ?_
    exact pow_joint_code_le (n := n (φ₁ i)) short short' (by rw [n_eq, n_eq']; omega) (by rw [n_eq]; omega)
  -- The saving exceeds the power kk of the short code.
  · have r₁ := (good₁ (t ⟨_, h⟩)).1
    have r₂ := (string₂ (s ⟨_, h⟩).1).trans (hb₂ _)
    have r₃ := small_size (n (φ₁ i)) (2 ^ p (φ₁ i)) (n₁ (t ⟨_, h⟩)) (n₂ (t ⟨_, h⟩))
      (ext e₀ (fun a => V (w₂ a)) (s ⟨_, h⟩).1)
    refine le_trans (le_of_eq (congrArg (fun u => (u + 2 ^ (i.1.2.2 + 4)) ^ kk) r₃)) ?_
    show _ ≤ 2 ^ ℓ (φ₁ i)
    rw [p_eq, ℓ_eq]
    exact pow_short_code_le_saving ((n_eq i).trans_le y₃) r₁
      (r₂.trans (pow_le_pow_mul (short'.trans (pow (by rw [n_eq']; omega))) k₂)) y₁ (ratio i)
  -- If the hypothesis holds for β, the generator is secure at a level above β. So β is within the bound, and at most
  -- the best level, at which both scales are then secure.
  · have bound := bounded (φ₂ i β) ((Nat.succ_pos _).trans_eq (J_eq' i _).symm)
      (ok_of' i β y₄ (high' i β) (hyp.1.mono (room ..)))
    rw [ce, par_eq', z_eq', J_eq', n_eq', L_eq'] at bound
    obtain ⟨le, hyp⟩ := hbest i β (le_trans (by rw [← hlev]; omega) bound) hyp
    exact ⟨⟨ok_of i (y₄.trans y₆) (high i _) (hyp.2.mono (room ..)),
      ok_of' i _ y₄ (high' i _) (hyp.1.mono (room ..))⟩, le⟩

end Pke.GeneralProof
