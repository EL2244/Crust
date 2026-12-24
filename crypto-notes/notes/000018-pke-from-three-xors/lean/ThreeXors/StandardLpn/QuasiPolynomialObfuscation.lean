import ThreeXors.GeneralTheorem.ExplicitTree.ObfuscationByMachines

/-! # Obfuscation in quasi-polynomial time

A family of obfuscators for circuits of size 2^x, with running time 2^O(x^B) and subexponential security, gives
obfuscators that run in quasi-polynomial time (`slowObfuscation_of_family`). They come in three forms: as families of
circuits, with a common random string, and without one.

The main theorem does not need this file. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Filter Pke.Keys Pke.IndependentFactors Unif Pke.WeakPrfs.Lin Pke.Schemes

/-- An obfuscator still runs in polynomial time when it draws its common random string itself and puts it in front of
the obfuscated program. -/
theorem joined_ptime {α : Type} {e : α → Unif.Tree} {t B : α → ℕ} {O : ∀ a, V (B a) → Obf (t a) (t a) (B a) (B a)}
    (h : UPub e O) :
    (PTime (ext e fun a => V (4 * (t a + t a + t a) ^ 2 + (B a + B a))) fun p =>
      (publishString (O p.1)).obf (left p.2, right p.2)) ∧
    PTime (ext e fun a => V (B a + B a + t a)) fun p => (publishString (O p.1)).eval (left p.2, right p.2) := by
  have hP := h.pub
  have hk : PTime e fun a => 4 * (t a + t a + t a) ^ 2 :=
    (PTime.const 4).mulNat (((h.inputs.addNat h.gates).addNat h.gates).powConst 2)
  constructor
  · have rest : PTime (ext e fun a => V (4 * (t a + t a + t a) ^ 2 + (B a + B a))) fun p => right p.2 :=
      .right hk.weaken (hP.addNat hP).weaken .var
    exact (PTime.left hP.weaken rest).finAppend
      (h.obf.substAlong (f := fun a (q : V (B a) × V (4 * (t a + t a + t a) ^ 2) × V (B a)) => (O a q.1).obf q.2)
         _ ptree_ext
        ((PTime.left hP.weaken rest).pair ((PTime.left hk.weaken .var).pair (.right hP.weaken hP.weaken rest))))
  · have rest : PTime (ext e fun a => V (B a + B a + t a)) fun p => left p.2 := .left (hP.addNat hP).weaken .var
    exact h.eval.substAlong (f := fun a (q : V (B a) × V (B a) × V (t a)) => (O a q.1).eval q.2) _ ptree_ext
      ((PTime.left hP.weaken rest).pair
         ((PTime.right hP.weaken hP.weaken rest).pair (.right (hP.addNat hP).weaken h.inputs.weaken .var)))

/-- An obfuscator that runs in time 2^O((log t)^A), and is correct and secure for nearly all common random strings,
gives all three forms. Fixing a good string gives the family of circuits, and drawing the string during obfuscation
removes it. -/
theorem slowObfuscation_of_common_string {A N : ℕ} (small : ∀ t, N ≤ t → 0 < t.log2 ^ A ∧ t ≤ 2 ^ t.log2 ^ A)
    {w r b : {t // N ≤ t} → ℕ} {O : ∀ t : {t // N ≤ t}, V (w t) → Obf t.1 t.1 (r t) (b t)}
    (time : UPub (inp (N ≤ ·) ([·]) fun t => t.log2 ^ A) O)
    (good : ∀ t, Good (O t) (2 ^ (t.1 + 1)) (lv (t.1 + 1)) (lv (t.1 + 1))) : StandardLpn.SlowObfuscation A := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- Both maps have circuits, and their sizes and all lengths are at most 2^(a (log t)^A).
  have small' (t : ℕ) (ht : N ≤ t) : 0 < t.log2 ^ A ∧ [t].length = 1 ∧ ∀ x ∈ [t], x ≤ 2 ^ t.log2 ^ A :=
    ⟨(small t ht).1, rfl, fun x hx => List.mem_singleton.1 hx ▸ (small t ht).2⟩
  have two : PTime (inp (N ≤ ·) ([·]) fun t => t.log2 ^ A) fun t => 2 ^ t.1.log2 ^ A := PTree.self.snd
  have hk := (PTime.const 4).mulNat (((time.inputs.addNat time.gates).addNat time.gates).powConst 2)
  obtain ⟨s₁, h₁, c₁⟩ := PTime.hasCirc
    (f := fun (a : {t // N ≤ t}) (q : V (w a) × V (4 * (a.1 + a.1 + a.1) ^ 2) × V (r a)) => (O a q.1).obf q.2)
    time.obf ((PSpace.cube time.pub).prod ((PSpace.cube hk).prod (.cube time.coins))) (.cube time.text)
  obtain ⟨s₂, h₂, c₂⟩ :=
    PTime.hasCirc (f := fun (a : {t // N ≤ t}) (q : V (w a) × V (b a) × V a.1) => (O a q.1).eval q.2)
    time.eval ((PSpace.cube time.pub).prod ((PSpace.cube time.text).prod (.cube time.inputs))) (.cube time.gates)
  obtain ⟨c, le⟩ := exists_le_two_pow_of_pbound small'
    ((((((hk.addNat time.pub).addNat time.coins).addNat time.text).addNat time.inputs).pbound.add h₁).add h₂)
  obtain ⟨a, ha⟩ : ∃ a, a = c + 2 := ⟨_, rfl⟩
  replace le (t) (ht : N ≤ t) : 4 * (t + t + t) ^ 2 + w ⟨t, ht⟩ + r ⟨t, ht⟩ + b ⟨t, ht⟩ + t + s₁ ⟨t, ht⟩ + s₂ ⟨t, ht⟩ ≤
      2 ^ (a * t.log2 ^ A) :=
    le a (by omega) ⟨t, ht⟩
  -- Pad all strings to that length, and extend the family to the small t.
  have time' := time.pad (two.two_pow_mul a)
  obtain ⟨F, eq⟩ := exists_extension_to_all_indices (Ok := (N ≤ ·))
      (β := fun t => V (2 ^ (a * t.log2 ^ A)) → Obf t t (2 ^ (a * t.log2 ^ A)) (2 ^ (a * t.log2 ^ A)))
    (fun _ _ => ⟨0, 0⟩) fun t => padObf (2 ^ (a * t.1.log2 ^ A)) (O t)
  replace time' : UPub (inp (N ≤ ·) ([·]) fun t => t.log2 ^ A) fun t => F t.1 := eq ▸ time'
  have good' (t) (ht : N ≤ t) : Good (F t) (2 ^ (t + 1)) (lv (t + 1)) (lv (t + 1)) := by
    rw [show F t = _ from congrFun eq ⟨t, ht⟩]
    exact (good ⟨t, ht⟩).pad (le_trans (by omega) (le t ht))
  have four (t : ℕ) := four_le (a := a) (n := t.log2 ^ A) (by omega)
  have pos (t : ℕ) := Nat.two_pow_pos (a * t.log2 ^ A)
  refine ⟨a, N, fun t ht => ?_, ⟨fun t => setupOnStrings (F t),
      runs_of_ptime (a₀ := a) (by omega) small' (fun t ht => ?_) time'.pub (ptime_setupOnStrings time').1,
      runs_of_ptime (a₀ := a) (by omega) small' (fun t ht => ?_) time'.gates (ptime_setupOnStrings time').2,
      fun t ht => ?_⟩,
    fun t => GateRows.ofObf (publishString (F t)),
      runs_of_ptime (a₀ := a) (by omega) small' (fun t ht => ?_) (time'.pub.addNat time'.pub) (joined_ptime time').1,
      runs_of_ptime (a₀ := a) (by omega) small' (fun t ht => ?_) time'.gates (joined_ptime time').2, fun t ht => ?_⟩
  -- The family of circuits: fix a good string.
  · have half : lv (t + 1) ≤ 1 / 2 ^ 1 := (lv_le (Nat.succ_pos t)).trans (le_of_eq (by unfold lv; norm_num))
    obtain ⟨y, fine⟩ := exists_not_of_rare (le_trans (good ⟨t, ht⟩) half)
    obtain ⟨errs, hides⟩ := not_not.1 fine
    have all := le t ht
    exact ⟨GateRows.ofObf (O ⟨t, ht⟩ y),
      GateRows.ofObf_fits (le_trans (by omega) all) (le_trans (by omega) all) (le_trans (by omega) all)
      (((c₁ ⟨t, ht⟩).comp_proj (f := fun p => (y, p)) ((IsProj.const _).prodMk .id)).mono (le_trans (by omega) all))
      (((c₂ ⟨t, ht⟩).comp_proj (f := fun p => (y, p)) ((IsProj.const _).prodMk .id)).mono (le_trans (by omega) all)),
      GateRows.ofObf_keeps errs, GateRows.ofObf_hides (hides_le hides (pow (Nat.le_succ _)) (lv_le (Nat.le_succ _)))⟩
  -- The obfuscator with a common random string: two bounds on lengths, and then correctness and security.
  · have := four t; have := le t ht; have := pos t; dsimp only; omega
  · have := four t; have := le t ht; have := pos t; dsimp only; omega
  · have few := (good' t ht).mono (pow (Nat.le_succ _)) (lv_le (Nat.le_succ _)) (lv_le (Nat.le_succ _))
    refine plain_le (n := 2 ^ (a * t.log2 ^ A)) (le_trans (Law.pr_mono _ fun y => mt fun fine => ?_) few)
    rw [setupOnStrings_fix]
    exact ⟨GateRows.ofObf_keeps fine.1, GateRows.ofObf_hides fine.2⟩
  -- The obfuscator that draws the string itself: again two bounds on lengths, and then correctness and security.
  · have := four t; have := le t ht; have := pos t
    show _ ≤ _ + (_ + _) ∧ _ + (_ + _) < _
    omega
  · have := four t; have := le t ht; have := pos t
    show _ ≤ _ + _ + _ ∧ _ + _ + _ < _
    omega
  · have nonneg : (0 : ℝ) ≤ lv (t + 1) := by unfold lv; positivity
    have twice : lv (t + 1) + lv (t + 1) ≤ lv t := by
      have := loss_lv (Z := 2) (x := 1) (β := t) (L := t + 1) le_rfl le_rfl
      rw [Nat.cast_two] at this
      linarith
    exact ⟨(two_mul _).symm, (two_mul _).symm,
      publishString_almostAlwaysCorrect ((good' t ht).mono le_rfl le_rfl (lv_le (Nat.le_succ _))),
      GateRows.ofObf_hides (hides_le (publishString_hides nonneg (good' t ht)) (pow (Nat.le_succ _)) twice)⟩

/-- Let obfuscator number x run in time 2^O(x^B), with 2^⌊x/(2r)⌋ bits of security. For circuits of size t, take
x = 4 r (⌊log t⌋ + 1). This gives about t² bits of security, which pays for the 2^t inputs, in time 2^O((log t)^A). -/
theorem slowObfuscation_of_family {A B x₀ N r : ℕ} {H : ℕ → ℕ → Prop} (B0 : 0 < B) (BA : B < A) (r0 : 0 < r)
    (h : ObfI (inp (x₀ ≤ ·) (fun x => [x]) (· ^ B)) (fun x => x.1) fun x => H x.1)
    (T : ∀ x ≥ N, H x (2 ^ (x / (2 * r)))) :
    StandardLpn.SlowObfuscation A := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨w, ρ, b, O, time, good⟩ := h
  -- For large t, the chosen x has x^B ≤ (log t)^A.
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ (x₀ + N + (8 * r) ^ B + 1) := ⟨_, rfl⟩
  have lg (t) (ht : M ≤ t) : x₀ + N + (8 * r) ^ B + 1 ≤ t.log2 :=
    (Nat.le_log2 ((Nat.two_pow_pos _).trans_le (hM ▸ ht)).ne').2 (hM ▸ ht)
  have lo (t : ℕ) : 2 * (t.log2 + 1) ≤ 2 * r * (2 * (t.log2 + 1)) := Nat.le_mul_of_pos_left _ (by omega)
  have hi (t) (ht : M ≤ t) : (2 * r * (2 * (t.log2 + 1))) ^ B ≤ t.log2 ^ A := by
    have l := lg t ht
    have a : 2 * r * (2 * (t.log2 + 1)) ≤ 8 * r * t.log2 :=
      (Nat.mul_le_mul_left _ (show _ ≤ 4 * t.log2 by omega)).trans_eq (by ring)
    refine (Nat.pow_le_pow_left a B).trans ?_
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ (show _ ≤ t.log2 by omega)).trans
      ((pow_succ' ..).ge.trans (Nat.pow_le_pow_right (by omega) BA))
  have lt (t : ℕ) : t + 1 ≤ 2 ^ (t.log2 + 1) := Nat.lt_log2_self
  -- So obfuscator number x can be run within the allowed time.
  let φ (t : {t // M ≤ t}) : {x // x₀ ≤ x} × ℕ × ℕ :=
    (⟨2 * r * (2 * (t.1.log2 + 1)), le_trans (by have := lg t.1 t.2; omega) (lo t.1)⟩, t.1, t.1)
  have ht : PTime (inp (M ≤ ·) ([·]) fun t => t.log2 ^ A) fun t => t.1 := PTree.self.fst.fst
  have two : PTime (inp (M ≤ ·) ([·]) fun t => t.log2 ^ A) fun t => 2 ^ t.1.log2 ^ A := PTree.self.snd
  have hx := (PTime.const (2 * r)).mulNat ((PTime.const 2).mulNat (ht.log2.addNat (.const 1)))
  have tree : PTree (inp (M ≤ ·) ([·]) fun t => t.log2 ^ A) fun t =>
      Unif.Tree.node (inp (x₀ ≤ ·) (fun x => [x]) (· ^ B) (φ t).1) (Coded.enc (φ t).2) :=
    PTree.node ((hx.cons .nil).pair ((PTime.const 2).powNat (hx.powConst B)
      (two.pbound.two_pow_of_le fun t => hi t.1 t.2))) (ht.pair ht)
  refine slowObfuscation_of_common_string (N := M) (fun t ht => ?_) (time.pull φ tree) fun ⟨t, ht⟩ => ?_
  · have a := ((lo t).trans (Nat.le_self_pow B0.ne' _)).trans (hi t ht)
    exact ⟨by omega, le_trans (Nat.le_succ t) ((lt t).trans (pow (by omega)))⟩
  -- It handles circuits of size t, and has at least 2t + 1 bits of security, of which t pay for the inputs.
  have up : t + 1 ≤ 2 ^ (2 * r * (2 * (t.log2 + 1))) := (lt t).trans (pow (le_trans (by omega) (lo t)))
  have hyp := T _ (le_trans (by have := lg t ht; omega) (lo t))
  rw [Nat.mul_div_cancel_left _ (by omega)] at hyp
  have sq : t + 1 + t ≤ 2 ^ (2 * (t.log2 + 1)) := by
    rw [pow_mul']
    exact le_trans (by nlinarith) (Nat.pow_le_pow_left (lt t) 2)
  refine le_trans
    (Law.pr_mono _ fun y => mt fun g => ⟨g.1, hides_le (g.2 _ hyp) (pow ((Nat.le_add_right ..).trans sq)) ?_⟩)
    ((good (φ ⟨t, ht⟩) (le_trans (Nat.le_succ t) up) (le_trans (Nat.le_succ t) up)).trans (lv_le up))
  have := loss_lv (Z := 2 ^ t) (β := t + 1) le_rfl sq
  rwa [Nat.cast_pow, Nat.cast_two] at this

/-- LPN with 2^⌊x/r⌋ bits of security is enough for schemes with β = 2^⌊x/(2r)⌋ bits, which call for A β + x^A. -/
theorem security_loss_le_subexponential (A r : ℕ) (r0 : 0 < r) :
    ∃ N, ∀ x ≥ N, A * 2 ^ (x / (2 * r)) + x ^ A ≤ 2 ^ (x / r) := by
  have ev : ∀ᶠ x : ℕ in atTop, A + x ^ A ≤ 2 ^ (x / (2 * r)) :=
    UpExp.eventually_le_two_pow (α := A) (by growth) (LowExp.id.div_const one_pos (by omega)) one_pos
  obtain ⟨N, ev⟩ := eventually_atTop.1 ev
  refine ⟨N, fun x hx => ?_⟩
  have two : x / (2 * r) + x / (2 * r) ≤ x / r :=
    (Nat.le_div_iff_mul_le r0).2 (le_of_eq_of_le (by ring) (Nat.div_mul_le_self x (2 * r)))
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos two)
  have q : x ^ A ≤ x ^ A * 2 ^ (x / (2 * r)) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [pow_add]
  exact le_trans (by rw [add_mul]; omega) (Nat.mul_le_mul_right _ (ev x hx))

/-- Hardness of LPN for size 2^L and advantage 2^-L implies the same for every smaller L. -/
theorem lpn_hard_mono {D Q a b L L' : ℕ} (h : StandardLpn.Hard D Q a b L) (le : L' ≤ L) : StandardLpn.Hard D Q a b L' :=
  fun A ⟨s, hs, C⟩ =>
  have up := Nat.pow_le_pow_right two_pos le
  have q : (1 : ℚ) / ((2 ^ L : ℕ) : ℚ) ≤ 1 / ((2 ^ L' : ℕ) : ℚ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.two_pow_pos _)) (Nat.cast_le.2 up)
  have g := h A ⟨s, hs.trans up, C⟩
  ⟨le_trans (α := ℚ) g.1 q, le_trans (α := ℚ) g.2 q⟩

end Pke.GeneralProof
