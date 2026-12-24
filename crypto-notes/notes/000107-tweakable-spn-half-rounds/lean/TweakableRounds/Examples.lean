import TweakableRounds.Introduction
import TweakableRounds.Time
import TweakableRounds.Examples.FieldLayer

/-!
# Examples

The hypotheses of the theorems can be met, by layers that are cheap to compute. And the definitions are not met by everything.
-/

noncomputable section
namespace TweakableRounds
open Complexity Cryptography QueryAlg Equiv Function

variable {X Tw : Type} {w : ℕ}

/-! ## Universal layers -/

/-- A layer in the style of TBPE has the value δ = (w + 1)/(N - w) that the introduction quotes. -/
theorem fieldLayer_superUniversal {F : Type} [Field F] [Fintype F] {z : Fin w → F} (distinct : Injective z)
    (nonzero : ∀ a, z a ≠ 0) : SuperUniversal ((w + 1) / (Fintype.card F - w)) (FieldLayer.layer z) :=
  have room : w < Fintype.card F := by
    simpa using Fintype.card_lt_of_injective_of_notMem z distinct (b := 0) fun ⟨a, zero⟩ => nonzero a zero
  ⟨FieldLayer.universal room distinct nonzero, FieldLayer.universal_symm room distinct nonzero⟩

/-- So the example on the front page has an instance, with these layers over the field of 2¹²⁸ elements. -/
theorem four_rounds_instance : ∃ z : Fin 256 → GaloisField 2 128,
    Secure ((FieldLayer.layer z).iid (Fin (4 + 1))) network (2 ^ 79) (2 ^ 79) (1 / 2) := by
  classical
  have := Fintype.ofFinite (GaloisField 2 128)
  have card := GaloisField.card 2 128 (by decide)
  obtain ⟨z⟩ : Nonempty (Fin 256 ↪ (GaloisField 2 128)ˣ) :=
    Embedding.nonempty_of_card_le (by norm_num [Fintype.card_units, Fintype.card_eq_nat_card.trans card])
  refine ⟨fun a => z a, four_rounds _ _ _ card fun _ => ?_⟩
  exact (fieldLayer_superUniversal (Units.val_injective.comp z.injective) fun a => (z a).ne_zero).mono
    (by norm_num [Fintype.card_eq_nat_card.trans card])

/-- A layer over a field of 2ⁿ elements, written in the coordinates `e`. -/
private def onStrings {F : Type} {n : ℕ} (e : F ≃ Str n) (T : Layer F F w) : Layer (Str n) (Str n) w :=
  fun t => (piCongrRight fun _ => e).permCongr (T (e.symm t))

private theorem Universal.onStrings {F : Type} {n : ℕ} (e : F ≃ Str n) {δ : ℝ} {layer : Law (Layer F F w)}
    (h : Universal δ layer) : Universal δ (layer.map (onStrings e)) where
  collision t x a t' x' a' ne := (layer.pr_mono fun _ same => e.injective same).trans
    (h.collision (e.symm t) (e.symm ∘ x) a (e.symm t') (e.symm ∘ x') a' fun same => ne (by
      simpa [e.symm.injective.comp_left.eq_iff] using same))
  constant t x a c := (layer.pr_mono fun _ same => e.eq_symm_apply.2 same).trans
    (h.constant (e.symm t) (e.symm ∘ x) a (e.symm c))

/-- On strings, such a layer takes O(w n²) gates. So the hypotheses on the layers in the statements with running times can be met. -/
theorem exists_cheap_layer {n : ℕ} (room : w < 2 ^ n) (hn : n ≠ 0) : ∃ layer : Law (Layer (Str n) (Str n) w),
    SuperUniversal ((w + 1) / (2 ^ n - w)) layer ∧
      ∀ T ∈ layer.support, HasCirc (access T) (2 * (w + 1) * n ^ 2 + (7 * w + 4) * n) := by
  classical
  have := Fintype.ofFinite (GaloisField 2 n)
  have card : Fintype.card (GaloisField 2 n) = 2 ^ n := Fintype.card_eq_nat_card.trans (GaloisField.card 2 n hn)
  obtain ⟨z⟩ : Nonempty (Fin w ↪ (GaloisField 2 n)ˣ) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_units, card, Fintype.card_fin]; omega)
  let e : GaloisField 2 n ≃ₗ[F2] Str n := (Module.finBasisOfFinrankEq _ _ (GaloisField.finrank 2 hn)).equivFun
  have universal := fieldLayer_superUniversal (Units.val_injective.comp z.injective) fun a => (z a).ne_zero
  rw [card, Nat.cast_pow, Nat.cast_ofNat] at universal
  refine ⟨(FieldLayer.layer _).map (onStrings e.toEquiv), ⟨universal.1.onStrings _, universal.2.onStrings e.toEquiv⟩,
    fun T mem => ?_⟩
  obtain ⟨_, possible, rfl⟩ := Law.mem_support_map.1 mem
  obtain ⟨⟨k, k'⟩, rfl⟩ := mem_support_law.1 possible
  -- In either direction, each block receives a constant and one common value, which is affine in the tweak and the state.
  have direction (c c' : Fin w → GaloisField 2 n) (d : GaloisField 2 n) :
      HasCirc (fun (q : Str n × Bool × (Fin w → Str n)) a => e (e.symm (q.2.2 a) + c a +
        d * FieldLayer.digest k.1 fun b => e.symm (q.2.2 b) + c' b + e.symm q.1)) (n * ((w + 1) * n + 2) + w * (2 * n)) := by
    let times (s : GaloisField 2 n) : Str n →ₗ[F2] Str n := e ∘ₗ LinearMap.mulRight F2 s ∘ₗ e.symm
    have common : IsAffine fun q : Str n × Bool × (Fin w → Str n) =>
        ∑ b, times (k.1 ^ (b.val + 1) * d) (q.2.2 b + e (c' b) + q.1) := by fun_prop
    have block (a) : HasCirc (fun p : (Str n × Bool × (Fin w → Str n)) × Str n => p.1.2.2 a + e (c a) + p.2) (2 * n) :=
      (((IsProj.hasCirc (s := 0) (by fun_prop)).add (IsProj.hasCirc (s := 0) (by fun_prop))).add
        (IsProj.hasCirc (s := 0) (by fun_prop))).mono (by simp; omega)
    refine ((common.hasCirc.share (.pi_const block)).mono (by simp; grind)).congr fun q => funext fun a => ?_
    simp [times, FieldLayer.digest, Finset.mul_sum, mul_comm, mul_left_comm, map_sum]
  have forward : HasCirc (fun q : Str n × Bool × (Fin w → Str n) => decide (q.2.1 = true)) 0 := by
    simpa using IsProj.id.snd.fst.hasCirc
  refine ((forward.ifThenElse (direction (fun a => k' * z a) 0 1)
    (direction (fun a => -(k' * z a)) (fun a => -(k' * z a)) (-(FieldLayer.scale w k.1)⁻¹))).mono (by simp; grind)).congr ?_
  rintro ⟨t, _ | _, x⟩ <;> refine funext fun a => congrArg e ?_
  · show e.symm (x a) - k' * z a - FieldLayer.digest k.1 (fun b => e.symm (x b) - k' * z b + e.symm t) / FieldLayer.scale w k.1 = _
    simp [sub_eq_add_neg, div_eq_inv_mul]
  · show e.symm (x a) + FieldLayer.digest k.1 (fun b => e.symm (x b) + e.symm t) + k' * z a = _
    simp [add_right_comm]

/-- With one block and one tweak, a layer may be a plain key addition. -/
theorem keyAddition_superUniversal [AddCommGroup X] [Fintype X] :
    SuperUniversal (1 / Fintype.card X) (law fun (key : X) (_ : Unit) => Equiv.addRight fun _ : Fin 1 => key) := by
  have universal (shift : Perm X) :
      Universal (1 / Fintype.card X) (law fun (key : X) (_ : Unit) => Equiv.addRight fun _ : Fin 1 => shift key) := by
    refine ⟨fun _ x a _ x' a' ne => ?_, fun _ x a c => ?_⟩
    · obtain rfl := Subsingleton.elim a a'
      refine ((unif X).pr_eq_zero fun key (e : x a + shift key = x' a + shift key) => ne ?_).trans_le (by simp)
      rw [show x = x' from funext fun b => Subsingleton.elim a b ▸ add_right_cancel e]
    · exact ((unif X).pr_mono fun key (e : x a + shift key = c) => by simp [← e]).trans_eq (pr_unif_eq (shift.symm (c - x a)))
  exact ⟨universal 1, (universal (Equiv.neg X)).1, (universal (Equiv.neg X)).2⟩

/-! ## Hash functions and block ciphers -/

/-- The hash function that multiplies the tweak by a matrix. -/
def linearHash {k n : ℕ} (B : Fin k → Str n) (t : Str k) : Str n := ∑ j, t j • B j

/-- A uniform matrix gives a family that is XOR-universal with δ = 2⁻ⁿ. Adding a uniform block makes it uniform as well. -/
theorem linearHash_universal (k n : ℕ) : XorUniversal (1 / 2 ^ n) (law (linearHash (k := k) (n := n))) ∧
    XorUniversal (1 / 2 ^ n) (shifted (law (linearHash (k := k) (n := n)))) ∧
      AlmostUniform (1 / 2 ^ n) (shifted (law (linearHash (k := k) (n := n)))) := by
  classical
  have xor : XorUniversal (1 / 2 ^ n) (law (linearHash (k := k) (n := n))) := fun t t' c ne => by
    obtain ⟨j, differ⟩ := Function.ne_iff.1 ne
    have one : t j + t' j = 1 := F2.add_eq_one_iff.2 differ
    have uniform : (law fun B : Fin k → Str n => linearHash B t + linearHash B t') = unif (Str n) := by
      simp only [linearHash, ← Finset.sum_add_distrib, ← add_smul]
      exact law_of_surjective (.mk' (fun B : Fin k → Str n => ∑ i, (t i + t' i) • B i) fun _ _ => by
        simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]) fun v => ⟨fun i => if i = j then v else 0, by simp [one]⟩
    exact (pr_eq_of_unif uniform c).trans_le (by simp)
  exact ⟨xor, xor.shifted, almostUniform_shifted _ le_rfl⟩

/-- These hash functions have small circuits. -/
theorem hasCirc_linearHash {k n : ℕ} (B : Fin k → Str n) : HasCirc (linearHash B) (2 * k * n) := by
  have := HasCirc.sum Finset.univ fun (j : Fin k) _ =>
    (IsProj.hasCirc (f := fun t : Str k => t j) (s := 0) (by fun_prop)).smul
      (IsProj.hasCirc (f := fun _ : Str k => B j) (s := 0) (by fun_prop))
  exact this.mono (by simp; grind)

/-- The two hypotheses on the block cipher can hold together. A table computes any permutation, and a uniform one is secure. -/
theorem uniform_blockCipher (n r q t : ℕ) :
    (∀ π ∈ (unif (Perm (Str n))).support, HasCirc (bothWays π) (2 ^ (n + 1) * (3 * n + 1))) ∧
      TimedIndist q t 0 ((unif (Perm (Str n))).map bothWays) (idealPermutation _) ∧
      TimedIndist q t 0 (((unif (Perm (Str n))).iid (Fin r)).map access) (idealCipher (Fin r) _) := by
  refine ⟨fun π _ => (HasCirc.table _).mono (by simp; grind), fun D _ => by simp [idealPermutation], fun D _ => ?_⟩
  rw [← unif_fun]
  exact (congrArg abs (sub_self _)).trans_le abs_zero.le

/-! ## What fails -/

/-- A single hash function is not an XOR-universal family. -/
theorem fixedHash_not_xorUniversal {n : ℕ} [Nontrivial Tw] (h : Tw → Str n) {δ : ℝ} (lt : δ < 1) :
    ¬XorUniversal δ (Law.pure h) := fun xor => by
  classical
  obtain ⟨t, t', ne⟩ := exists_pair_ne Tw
  exact not_le.2 lt (by simpa [Law.pr_pure] using xor t t' (h t + h t') ne)

/-- With two or more rounds, (Forward) rules out using one keyed layer, with the same key, in every place. -/
theorem sharedKey_not_forward [Nonempty X] [Nonempty Tw] {r : ℕ} (layer : Law (Layer Tw X (w + 1))) {δ : ℝ} (lt : δ < 1) :
    ¬Forward δ (layer.map fun T (_ : Fin (r + 2 + 1)) => T) := fun forward => by
  obtain ⟨t⟩ := ‹Nonempty Tw›
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨T, possible⟩ := layer.support_nonempty
  have given := universalGiven_map.1 (forward ⟨1, by omega⟩ (by simp))
  have pos := Law.pr_fiber_pos (fun T (_ : {k : Fin (r + 2 + 1) // k < ⟨1, by omega⟩}) => T) possible
  have rare := (given _ pos).constant t (fun _ => x) 0 (T t (fun _ => x) 0)
  rw [Law.pr_map, Law.pr_eq_one_iff.2 fun T' mem => by
    rw [congrFun ((Law.mem_support_cond pos).1 mem).2 ⟨0, by simp [Fin.lt_def]⟩]] at rare
  exact not_le.2 lt rare

/-- So does (Backward). -/
theorem sharedKey_not_backward [Nonempty X] [Nonempty Tw] {r : ℕ} (layer : Law (Layer Tw X (w + 1))) {δ : ℝ} (lt : δ < 1) :
    ¬Backward δ (layer.map fun T (_ : Fin (r + 2 + 1)) => T) := fun backward => by
  obtain ⟨t⟩ := ‹Nonempty Tw›
  obtain ⟨y⟩ := ‹Nonempty X›
  obtain ⟨T, possible⟩ := layer.support_nonempty
  have given := universalGiven_map.1 (backward ⟨2, by omega⟩ (by simp))
  have pos := Law.pr_fiber_pos (fun T (_ : {k : Fin (r + 2 + 1) // k.val + 1 < 2 ∨ 2 < k.val}) => T) possible
  have rare := (given _ pos).constant t (fun _ => y) 0 ((T t).symm (fun _ => y) 0)
  rw [Law.pr_map, Law.pr_eq_one_iff.2 fun T' mem => by rw [congrFun ((Law.mem_support_cond pos).1 mem).2 ⟨0, by simp⟩]] at rare
  exact not_le.2 lt rare

/-- A cipher without a key is not a strong pseudorandom permutation: one query and `2 n` gates tell it from a uniform one. -/
theorem fixedCipher_not_timedIndist {n : ℕ} (π : Perm (Str n)) {η : ℝ} (lt : η < 1 - 1 / 2 ^ n) :
    ¬TimedIndist 1 (2 * n) η ((Law.pure π).map bothWays) (idealPermutation _) := fun secure => by
  classical
  have asks : Within (Q := Bool × Str n) (R := Str n) 1 0 fun O => ((), O (true, 0)) :=
    ((Within.start (q := 0) (t := 0)).gates ((IsProj.const ((), true, (0 : Str n))).hasCirc (s := 0))).query
  have test := ((IsProj.id (α := Unit × Str n)).snd.hasCirc (s := 0)).decideEq ((IsProj.const (π 0)).hasCirc (s := 0))
  have small := secure _ ((asks.gates test).mono le_rfl (by simp))
  have ideal : ((idealPermutation (Str n)).pr fun O => decide (O (true, 0) = π 0) = true) = 1 / 2 ^ n := by
    simpa [idealPermutation, bothWays] using pr_eq_of_unif (law_perm_apply (0 : Str n)) (π 0)
  rw [ideal, Law.pr_map, Law.pr_pure, ite_eq_left (by simp [bothWays])] at small
  exact not_le.2 lt ((le_abs_self _).trans small)

/-- On two or more blocks, a fixed map followed by a key addition, as in AES, is not universal: anyone can find two inputs whose
outputs agree in a block. -/
theorem fixedLayer_not_universal [AddCommGroup X] [Nontrivial X] [Nonempty Tw] (L : Perm (Fin (w + 2) → X))
    (keys : Law (Tw → Fin (w + 2) → X)) {δ : ℝ} (lt : δ < 1) :
    ¬Universal δ (keys.map fun key t => Equiv.addRight (key t) * L) := fun universal => by
  obtain ⟨t⟩ := ‹Nonempty Tw›
  obtain ⟨c, nonzero⟩ := exists_ne (0 : X)
  have rare := universal.collision t (L.symm (Fin.cons 0 fun _ => c)) 0 t (L.symm 0) 0 fun e =>
    nonzero (congrFun (L.symm.injective (congrArg (·.2.1) e)) (Fin.succ 0))
  rw [Law.pr_map, keys.pr_eq_one fun key => by simp] at rare
  exact not_le.2 lt rare

/-- The game can be lost. Without keys, anyone can run the network, and one cipher query with `w` lookups in each S-box shows this. -/
theorem fixedLayers_insecure [Fintype X] [Nonempty X] [Finite Tw] [Nonempty Tw] {r : ℕ} (T : Fin (r + 1) → Layer Tw X w)
    {bound : ℝ} (lt : bound < 1 - 1 / Fintype.card (Fin w → X)) : ¬Secure (Law.pure T) network 1 w bound := fun secure => by
  classical
  obtain ⟨t⟩ := id ‹Nonempty Tw›
  obtain ⟨x⟩ : Nonempty (Fin w → X) := inferInstance
  let relay (z : Fin r × Bool × X) : QueryAlg (Query 1 Tw (Fin w → X) r X) ((Fin w → X) ⊕ X) X :=
    ask (.inr z) fun answer => ret (answer.elim (fun _ => z.2.2) id)
  let D : QueryAlg (Query 1 Tw (Fin w → X) r X) _ Bool := ask (.inl ((0, t), true, x)) fun y =>
    ((networkProgram T (t, true, x)).subst relay).map fun y' => decide (y = .inl y')
  have run (E : Fin 1 × Tw → Perm (Fin w → X)) (S : Fin r → Perm X) :
      D.run (Sum.map (access E) (access S)) = true ↔ E (0, t) x = network T S t x := by
    have computes : (networkProgram T (t, true, x)).run (access S) = network T S t x := (networkProgram_computes T).run_eq S _
    simp only [D, run_ask, run_map, run_subst, decide_eq_true_iff, ← computes]
    exact Sum.inl_injective.eq_iff
  have real : (realWorld (Law.pure T) network 1).pr (D.run · = true) = 1 := by
    simp only [realWorld, Law.iid, Law.pi_pure, Law.bind_eq, Law.pure_eq, Law.pr_bind, Law.ex_pure, Law.pr_pure, run, ite_true]
    exact Law.ex_const _ _
  have uniform (y : Fin w → X) :
      ((unif (Fin 1 × Tw → Perm (Fin w → X))).pr fun E => E (0, t) x = y) = 1 / Fintype.card (Fin w → X) := by
    rw [unif_fun, Law.pr_pi_apply (fun _ => unif (Perm (Fin w → X))) (0, t) fun π => π x = y, pr_eq_of_unif (law_perm_apply x)]
  have ideal : (idealWorld 1).pr (D.run · = true) = 1 / Fintype.card (Fin w → X) :=
    (Law.ex_comm ..).trans ((Law.ex_congr (unif _) fun S => ((unif _).pr_congr fun E => run E S).trans (uniform _)).trans
      (Law.ex_const _ _))
  have free (A : QueryAlg (Fin r × Bool × X) X (Fin w → X)) : A.CostsAtMost (fun _ => 0) 0 := by induction A <;> simp [*]
  have small := secure 1 D ⟨⟨le_rfl, fun _ => ((free _).subst (by simp [relay])).map _⟩,
    fun i => ⟨w.zero_le, fun _ => (((networkProgram_computes T).costs i _).subst (by simp [relay])).map _⟩⟩
  rw [QueryAlg.advantage, real, ideal] at small
  exact not_le.2 lt ((le_abs_self _).trans small)

/-- Ask a fixed family of queries. -/
private theorem exists_batch {ι Q R : Type} [Fintype ι] (z : ι → Q) : ∃ A : QueryAlg Q R (ι → R),
    (∀ O, A.run O = fun a => O (z a)) ∧ ∀ cost, A.CostsAtMost cost (∑ a, cost (z a)) := by
  have tuple : ∀ k (z : Fin k → Q), ∃ A : QueryAlg Q R (Fin k → R),
      (∀ O, A.run O = fun a => O (z a)) ∧ ∀ cost, A.CostsAtMost cost (∑ a, cost (z a)) := by
    intro k
    induction k with
    | zero => exact fun z => ⟨ret Fin.elim0, fun _ => funext fun a => a.elim0, fun _ => trivial⟩
    | succ k ih =>
      intro z
      obtain ⟨A, run, costs⟩ := ih fun a => z a.succ
      refine ⟨ask (z 0) fun y => A.map (Fin.cons y), fun O => funext fun a => ?_, fun cost => ?_⟩
      · cases a using Fin.cases <;> simp [run]
      · simpa [Fin.sum_univ_succ] using fun _ => (costs cost).map _
  obtain ⟨A, run, costs⟩ := tuple _ (z ∘ (Fintype.equivFin ι).symm)
  refine ⟨A.map (· ∘ Fintype.equivFin ι), fun O => funext fun a => by simp [run], fun cost => ?_⟩
  exact (Equiv.sum_comp (Fintype.equivFin ι).symm fun a => cost (z a)) ▸ (costs cost).map _

/-- Secret keys do not help against a search through all of them. Read the S-boxes whole, encrypt `q` plaintexts, and test whether
some key fits. This works for every cipher, as soon as the keys are fewer than the possible lists of `q` ciphertexts. -/
theorem keySearch_insecure {M K : Type} [Fintype X] [Finite Tw] [Nonempty Tw] [Fintype M] {r q : ℕ} (keys : Law K)
    (C : K → (Fin r → Perm X) → Tweakable Tw M) (room : q ≤ Fintype.card M) {bound : ℝ}
    (lt : bound < 1 - keys.support.card / (Fintype.card M).descFactorial q) : ¬Secure keys C q (Fintype.card X) bound := fun secure => by
  classical
  obtain ⟨t⟩ := id ‹Nonempty Tw›
  obtain ⟨x⟩ : Nonempty (Fin q ↪ M) := Embedding.nonempty_of_card_le (by simpa using room)
  obtain ⟨A, answers, costs⟩ := exists_batch (Q := Query 1 Tw M r X) (R := M ⊕ X)
    (Sum.map (fun j : Fin q => ((0, t), true, x j)) fun z : Fin r × X => (z.1, true, z.2))
  let D := A.map fun answer => decide (∃ key ∈ keys.support, ∃ S : Fin r → Perm X,
    (∀ i u, answer (.inr (i, u)) = .inr (S i u)) ∧ ∀ j, answer (.inl j) = .inl (C key S t (x j)))
  have run (E : Fin 1 × Tw → Perm M) (S : Fin r → Perm X) : D.run (Sum.map (access E) (access S)) = true ↔
      ∃ key ∈ keys.support, ∀ j, E (0, t) (x j) = C key S t (x j) := by
    simp only [D, run_map, answers, decide_eq_true_iff, Sum.map_inl, Sum.map_inr, access, bothWays, ite_true, Sum.inl.injEq,
      Sum.inr.injEq]
    refine exists_congr fun key => and_congr_right fun _ => ⟨fun ⟨S', same, fits⟩ => ?_, fun fits => ⟨S, fun _ _ => rfl, fits⟩⟩
    rwa [show S = S' from funext fun i => Equiv.ext (same i)]
  have real : (realWorld keys C 1).pr (D.run · = true) = 1 := Law.pr_eq_one_iff.2 fun O mem => by
    simp only [realWorld, Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.support_pure, Finset.mem_singleton] at mem
    obtain ⟨key, possible, S, -, rfl⟩ := mem
    exact (run _ S).2 ⟨key 0, Law.mem_support_pi.1 possible 0, fun _ => rfl⟩
  have fits (π : Perm M) : ((unif (Fin 1 × Tw → Perm M)).pr fun E => ∀ j, E (0, t) (x j) = π (x j)) =
      1 / (Fintype.card M).descFactorial q := by
    rw [unif_fun, Law.pr_pi_apply (fun _ => unif (Perm M)) (0, t) fun ρ => ∀ j, ρ (x j) = π (x j)]
    simpa using pr_perm_forall_eq x.injective (π.injective.comp x.injective)
  have ideal : (idealWorld 1).pr (D.run · = true) ≤ keys.support.card / (Fintype.card M).descFactorial q :=
    (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun S => (((unif _).pr_congr fun E => run E S).trans_le
      (Law.pr_exists_mem_le_card_mul _ _ fun key _ => (fits (C key S t)).le)).trans_eq (mul_one_div ..))
  have small := secure 1 D ⟨((costs _).mono (by simp)).map _,
    fun i => ((costs _).mono (by rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right]; simp)).map _⟩
  rw [QueryAlg.advantage, real] at small
  linarith [le_abs_self (1 - (idealWorld (Tw := Tw) (M := M) (r := r) (X := X) 1).pr (D.run · = true))]

end TweakableRounds
