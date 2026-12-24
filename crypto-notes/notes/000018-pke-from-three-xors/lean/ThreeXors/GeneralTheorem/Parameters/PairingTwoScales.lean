import ThreeXors.Background.Arithmetic.BestLevel
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Compression.RunningTime.PolynomialTimeCompression
import ThreeXors.GeneralTheorem.Parameters.StatementsAtScales
import ThreeXors.GeneralTheorem.Parameters.WeakeningDepthAndSecurity
import ThreeXors.IndependentFactors.RunningTime.ShiftValidityTests
import ThreeXors.IndependentFactors.Shifts.Reduction.CombiningSelectors
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.PointwiseEvaluation
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.OneSideHidesCofactor
import ThreeXors.PublicKeys.Encryption.PolynomialTimeOnStrings

/-! # An encoding at a large scale and a generator at a small one

The obfuscated programs contain seeds of the generator, and compression has to save a large power of their size. So the
generator is taken from a scale that is smaller by a constant factor, as in Section 29.4. The two are drawn from the two
parts of one public string. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.Schemes
open Filter Notions Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Pke.LookupMatrices Unif

/-- A family of spaces of strings, reindexed along φ. -/
@[reducible] def pullSpaces {α α' : Type} (S : Spaces α) (φ : α' → α) : Spaces α' :=
  @Spaces.mk α' (fun a => S.1 (φ a)) (fun a => S.bits _) (fun a => S.coded _) (fun a => S.codedIdx _)
    (fun a => S.group _) (fun a => S.linear _) fun a => S.finite _

/-- If the tests on the two parts of a string each fail with probability 2^-(T + 1), then both pass except with
probability 2^-T. -/
theorem rare_halves {m n T : ℕ} {P : V m → Prop} {P' : V n → Prop}
    (h : Rare (T + 1) fun y => ¬P y) (h' : Rare (T + 1) fun y => ¬P' y) :
    Rare T fun y : V (m + n) => ¬(P (left y) ∧ P' (right y)) :=
  ((((Rare.prod (X := V n) fun _ => h).comp_equiv (Equiv.prodComm ..)).or (Rare.prod (X := V m) fun _ => h')).comp_equiv
    (Fin.appendEquiv ..).symm).mono fun _ bad => not_and_or.1 bad

/-- The code of an index is at most eight times as long as a table. -/
theorem size_of_code_le {α : Type} {par : α → Unif.Tree} {z J n : α → ℕ} (a : α) (h₁ : (par a).size ≤ 2 ^ n a)
    (h₂ : z a ≤ n a) (h₃ : J a ≤ 2 ^ n a) (h₄ : 4 ≤ n a) : (code par z J n a).size + 1 ≤ 2 ^ (n a + 3) := by
  have e : (code par z J n a).size = (par a).size +
      ((Coded.enc (z a)).size + ((Coded.enc (J a)).size + (Coded.enc (2 ^ n a)).size + 1) + 1) + 1 := rfl
  have := (n a).lt_two_pow_self
  have : 2 ^ 4 ≤ 2 ^ n a := Nat.pow_le_pow_right two_pos h₄
  rw [e, size_enc_nat, size_enc_nat, size_enc_nat, pow_add]
  omega

/-- The size of a code that holds four numbers in unary and a further code T. The short code `small` of `AtTwoScales`
has this form. -/
theorem small_size (a b c d : ℕ) (T : Unif.Tree) :
    (Unif.Tree.node (Coded.enc (a, b, c, d)) T).size = 2 * a + 2 * b + 2 * c + 2 * d + T.size + 8 := by
  have e : (Unif.Tree.node (Coded.enc (a, b, c, d)) T).size =
      ((Coded.enc a).size + ((Coded.enc b).size + ((Coded.enc c).size + (Coded.enc d).size + 1) + 1) + 1) +
        T.size + 1 := rfl
  rw [e, size_enc_nat, size_enc_nat, size_enc_nat, size_enc_nat]
  omega

/-- If the scale and the number of coordinates are linear in m, the code is computable in time polynomial in 2^m. -/
theorem ptree_code_of_linear_scale {α : Type} {par : α → Unif.Tree} {z J n : α → ℕ} {φ : ℕ → α} {π : Unif.Tree}
    {U C z₁ : ℕ} (h₁ : ∀ m, par (φ m) = π) (h₂ : ∀ m, z (φ m) = C * (m + z₁)) (h₃ : ∀ m, J (φ m) = 2 ^ m + 9)
    (h₄ : ∀ m, n (φ m) = U * (C * (m + z₁))) :
    PTree (budget id) fun m => code par z J n (φ m) := by
  have a : PTime (budget id) fun m => C * (m + z₁) := (PTime.const C).mulNat (ptime_level.addNat (.const z₁))
  have b : PTime (budget id) fun m => 2 ^ m + 9 := ptime_two_pow.addNat (.const 9)
  have c : PTime (budget id) fun m => 2 ^ (U * (C * (m + z₁))) :=
    (((ptime_two_pow.mulNat (.const (2 ^ z₁))).congr (g := fun m => 2 ^ (m + z₁))
      fun _ => pow_add ..).two_pow_mul C).two_pow_mul U
  exact ((PTree.const π).node (a.pair (b.pair c))).congr fun m => by rw [code, h₁, h₂, h₃, h₄]

/-- **Two scales.** The generator is taken at a scale near m, and the encoding at C times this scale, where C is so
large that the generator's code and public string have size at most 2^z for the larger scale z. As the level we take the
best one for which the three objects exist. The code omits the level, so the algorithms need not know it. -/
theorem paired (H : AtOneScale) : AtTwoScales := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨E, Epos, α, par, z, J, n, p, ℓ, L, ok, tabs, gens, sc⟩ := H
  obtain ⟨w₁, Q₁, n₁, n₂, d, σ, Ω, K, K', A, R, X, hw₁, hp, hQ₁, tables, rare₁, good₁⟩ := tabs
  obtain ⟨w₂, Q₂, N, c, G, hw₂, hQ₂, progs, rare₂, good₂⟩ := gens
  have hJ : PTime (code par z J n) J := PTree.self.snd.snd.fst
  have hn2 : PTime (code par z J n) fun a => 2 ^ n a := PTree.self.snd.snd.snd
  have hn : PTime (code par z J n) n := hn2.log2.congr fun _ => Nat.log2_two_pow.symm
  have cs := @size_of_code_le α par z J n
  have pc := @ptree_code_of_linear_scale α par z J n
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
  refine ⟨E, Epos, γ, e, fun q => n q.1.1, fun q => p q.1.1, fun q => ℓ q.1.1, fun q => J q.1.2 - 1, fun q => L q.1.1,
    fun q => w₁ q.1.1 + w₂ q.1.2, fun q => ok q.1.1 ∧ ok q.1.2, Q,
    fun a => n₁ (t a), fun a => n₂ (t a), fun a => d (t a), fun a => σ (t a), fun a => N (s a), fun a => c (s a),
    pullSpaces Ω t, pullSpaces K t, pullSpaces K' t, pullSpaces A t, pullSpaces R t,
    fun a => X (t a), fun a => G (s a), small, 2 * k₁ + 2,
    ⟨hw, hn2.pull _ one, hQ, tables, le, nums.snd.snd.fst, nums.snd.snd.snd, nums.fst, nums.snd.fst,
      (hJ.pull _ low).subNat (.const 1), progs⟩, fun q => ?_, fun a => ?_, fun kk x => ?_⟩
  -- The test rarely fails.
  · exact rare_halves (P := fun y => Q₁ ⟨q.1.1, y⟩) (P' := fun y => Q₂ ⟨q.1.2, y⟩)
      ((rare₁ q.1.1).of_le (by have := q.2; beta_reduce; omega))
      ((rare₂ q.1.2).of_le (by have := q.2; beta_reduce; omega))
  -- Correctness, compression and security are inherited.
  · obtain ⟨-, correct, cost_pos, saves, secure⟩ := good₁ (t a)
    refine ⟨correct, cost_pos, saves, fun h => ⟨secure h.1, ?_⟩⟩
    have eq : L a.1.1.1.1 ≤ L a.1.1.1.2 := a.1.1.2.2.2.le
    exact (good₂ (s a) h.2).mono (pow eq) (lv_le eq)
  -- The constants. The larger scale is C times the smaller one.
  obtain ⟨j₀, sc⟩ := sc (2 * kk) x
  refine ⟨j₀, fun j hj g g2 gg => ?_⟩
  obtain ⟨π, P, Λ, Y, Kc, F, z₀, hY, ratio, sc⟩ := sc j hj g g2 gg
  obtain ⟨U, hU⟩ : ∃ U, U = 2 ^ (E * j) := ⟨_, rfl⟩
  have Upos : 0 < U := hU ▸ Nat.two_pow_pos _
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * k₂ * U + 1 := ⟨_, rfl⟩
  have Cpos : 0 < C := by omega
  obtain ⟨f, hf⟩ : ∃ f, f = F * (kk * (1 + U * (2 * C)) + Kc * (2 * C)) := ⟨_, rfl⟩
  -- At the scale m, take the best level at which the three objects exist.
  obtain ⟨best, hbest⟩ := Classical.axiomOfChoice fun m => Alt.best (ThreeObjectsAt E x j g (2 * C) Y f m) (2 ^ m)
  obtain ⟨lev, hlev⟩ : ∃ lev : ℕ → ℕ,
      ∀ m, lev m = kk * (best m + U * (C * (m + (z₀ + 4)))) + Kc * (C * (m + (z₀ + 4))) := ⟨_, fun _ => rfl⟩
  have up (y : ℕ) : y ≤ C * y := Nat.le_mul_of_pos_left _ Cpos
  have upU (y : ℕ) : y ≤ U * y := Nat.le_mul_of_pos_left _ Upos
  -- The indices φ₁ m at the larger scale and φ₂ m at the smaller one.
  obtain ⟨φ₁, h₁⟩ := Classical.axiomOfChoice fun m =>
    sc (C * (m + (z₀ + 4))) (le_trans (by omega) (up _)) (2 ^ m + 9) (lev m)
  obtain ⟨φ₂, h₂⟩ := Classical.axiomOfChoice fun m => sc (1 * (m + (z₀ + 4))) (by omega) (2 ^ m + 9) (lev m)
  have ev : ∀ᶠ y : ℕ in atTop, U * y ≤ 2 ^ y := by growth
  obtain ⟨z₁, ev⟩ := eventually_atTop.1 ev
  refine ⟨2 * C, Y, f, z₀ + 4 + z₁ + π.size, fun m => ⟨(φ₁ m, φ₂ m), (h₁ m).2.2.1.trans (h₂ m).2.2.1.symm,
      (Nat.succ_pos _).trans_eq (h₂ m).2.2.1.symm, (h₁ m).2.2.2.2.2.2.1.trans (h₂ m).2.2.2.2.2.2.1.symm⟩, by omega, hY,
    PTree.node (pc (fun m => (h₁ m).1) (fun m => (h₁ m).2.1) (fun m => (h₁ m).2.2.1) fun m => (h₁ m).2.2.2.1)
      (pc (fun m => (h₂ m).1) (fun m => (h₂ m).2.1) (fun m => (h₂ m).2.2.1) fun m => (h₂ m).2.2.2.1), fun m hm => ?_⟩
  -- Fix m. The two scales are C y and y, and primed names refer to the smaller one.
  obtain ⟨par_eq, z_eq, J_eq, n_eq, p_eq, ℓ_eq, L_eq, ok_of⟩ := h₁ m
  obtain ⟨par_eq', z_eq', J_eq', n_eq', -, -, -, ok_of'⟩ := h₂ m
  have hl := hlev m
  rw [one_mul] at z_eq' n_eq' ok_of'
  rw [← hU] at n_eq n_eq'
  obtain ⟨y, hy⟩ : ∃ y, y = m + (z₀ + 4) := ⟨_, rfl⟩
  rw [← hy] at z_eq n_eq p_eq ℓ_eq ok_of z_eq' n_eq' ok_of' hl
  have y₁ := up y
  have y₂ := upU y
  have y₃ := upU (C * y)
  have y₄ : U * y ≤ U * (C * y) := Nat.mul_le_mul_left _ y₁
  have y₅ : C * y ≤ 2 * C * m := by rw [mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have mp := m.lt_two_pow_self
  have Jy : 2 ^ m + 9 ≤ 2 ^ y := le_trans (by rw [pow_add]; omega) (pow (show m + 4 ≤ y by omega))
  have my : 2 ^ (m + 3) ≤ 2 ^ y := pow (by omega)
  have p₁ := pow y₁
  have p₂ := pow y₂
  have p₃ := pow y₃
  have short := cs (φ₁ m) (by rw [par_eq, n_eq]; omega) (by omega) (by rw [J_eq, n_eq]; omega) (by omega)
  have short' := cs (φ₂ m) (by rw [par_eq', n_eq']; omega) (by omega) (by rw [J_eq', n_eq']; omega) (by omega)
  refine ⟨by show _ ≤ J (φ₂ m) - 1; omega, by show _ ≤ n (φ₁ m); omega, fun v => ?_, fun v h => ?_, fun β hβ hyp => ?_⟩
  -- The joint code has size 2^O(n).
  · refine le_trans (Nat.add_le_add_right ((string₁ _).trans (hb₁ _)) _) ?_
    show ((e₀ (φ₁ m)).size + (e₀ (φ₂ m)).size + 1 + 1) ^ k₁ + _ ≤ 2 ^ ((2 * k₁ + 2) * n (φ₁ m))
    have q₁ := pow (show n (φ₂ m) + 3 ≤ n (φ₁ m) + 3 by omega)
    have q₂ := pow (show n (φ₁ m) + 3 + 1 ≤ 2 * n (φ₁ m) by omega)
    rw [pow_succ] at q₂
    have q₃ := pow_le_pow_mul (show (e₀ (φ₁ m)).size + (e₀ (φ₂ m)).size + 1 + 1 ≤ 2 ^ (2 * n (φ₁ m)) by omega) k₁
    have q₄ := pow (show 2 * n (φ₁ m) * k₁ ≤ 2 * n (φ₁ m) * k₁ + n (φ₁ m) by omega)
    have q₅ := pow (show m + 3 ≤ 2 * n (φ₁ m) * k₁ + n (φ₁ m) by omega)
    have q₆ := pow (show 2 * n (φ₁ m) * k₁ + n (φ₁ m) + 1 ≤ (2 * k₁ + 2) * n (φ₁ m) by
      have : (2 * k₁ + 2) * n (φ₁ m) = 2 * n (φ₁ m) * k₁ + 2 * n (φ₁ m) := by ring
      omega)
    rw [pow_succ] at q₆
    omega
  -- The short code has size O(2^((P + 1) C y)), so its power kk is at most the saving.
  · have r₁ := (good₁ (t ⟨_, h⟩)).1
    have r₂ := (string₂ (s ⟨_, h⟩).1).trans (hb₂ _)
    have r₃ := small_size (n (φ₁ m)) (2 ^ p (φ₁ m)) (n₁ (t ⟨_, h⟩)) (n₂ (t ⟨_, h⟩))
      (ext e₀ (fun a => V (w₂ a)) (s ⟨_, h⟩).1)
    change _ ≤ n (φ₁ m) at r₁
    change _ ≤ ((e₀ (φ₂ m)).size + 1) ^ k₂ at r₂
    refine le_trans (le_of_eq (congrArg (fun u => (u + 2 ^ (m + 3)) ^ kk) r₃)) ?_
    show _ ≤ 2 ^ ℓ (φ₁ m)
    have q₁ := pow_le_pow_mul (short'.trans (pow (show _ ≤ 2 * (U * y) by omega))) k₂
    have q₂ := pow (show 2 * (U * y) * k₂ ≤ C * y by
      have : C * y = 2 * (U * y) * k₂ + y := by rw [hC]; ring
      omega)
    have q₃ := ev (C * y) (by omega)
    rw [p_eq, ℓ_eq]
    have q₄ := pow (show P * (C * y) ≤ P * (C * y) + C * y by omega)
    have q₅ := pow (show C * y ≤ P * (C * y) + C * y by omega)
    refine (pow_le_pow_mul (u := 2) (k := P * (C * y) + C * y + 4) (by rw [pow_add _ _ 4]; omega) kk).trans (pow ?_)
    refine le_trans ?_ (Nat.mul_le_mul_right _ ratio)
    rw [show 2 * kk * (P + 1) * (C * y) = (2 * (P * (C * y)) + 2 * (C * y)) * kk by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  -- The three objects at the best level make both scales secure.
  · obtain ⟨le, hyp⟩ := hbest m β hβ hyp
    have room : F * lev m ≤ f * (best m + m) := by
      rw [hf, mul_assoc, hl]
      refine Nat.mul_le_mul_left _ ?_
      have u₁ : C * y ≤ 2 * C * (best m + m) := y₅.trans (Nat.mul_le_mul_left _ (by omega))
      have u₂ := Nat.mul_le_mul_left U u₁
      rw [add_mul, mul_assoc kk, mul_assoc Kc, add_mul, one_mul, mul_assoc U]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ u₁)
    have Ky := Nat.mul_le_mul_left Kc y₁
    obtain ⟨pads, ⟨D₁, depth, prf⟩, hint⟩ := hyp (C * y) (by omega) y₅
    obtain ⟨pads', ⟨D₂, depth', prf'⟩, hint'⟩ := hyp y (by omega) (by omega)
    refine ⟨⟨ok_of (by omega) (by omega) (hasPads_mono pads room) ((prf.deep depth).mono room) (hint.mono room),
      ok_of' Jy (by omega) (hasPads_mono pads' room) ((prf'.deep depth').mono room) (hint'.mono room)⟩, ?_⟩
    show kk * (β + n (φ₁ m)) ≤ L (φ₁ m)
    rw [L_eq, hl, n_eq]
    exact le_add_right (Nat.mul_le_mul_left _ (by omega))

end Pke.Schemes
