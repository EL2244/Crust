import Vrf.Lattice.Proof.Altered.Plan
import Vrf.Lattice.Proof.Correct.Inject
import Vrf.Lattice.Proof.Bytes.Table
/-! # Each body is the encoding of a tame state, and tame states that agree in every layer have one encoding -/
noncomputable section
namespace Vrf.Lattice.Altered
open Coding
variable {M : Masked} {n : ℕ} {m m' : Blocks (M.ℓ + 1) n} {φ φ' : Blocks M.ℓ n}

theorem B_pos (M : Masked) : (0 : ℤ) < M.B := by simp [Masked.B]
theorem running_succ (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n) {d : ℕ} (h : d < M.ℓ) (i k) : M.running m φ (d + 1) i k =
    M.running m φ d i k + M.B ^ d * (floors M m φ ⟨d, by omega⟩ i k % M.B) := by
  simp [Masked.running, h, floors, Masked.argument, Masked.width]
theorem running_range (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n) {e : ℕ} (he : e ≤ M.ℓ) (i k) :
    0 ≤ M.running m φ e i k ∧ M.running m φ e i k < M.B ^ e := by
  induction e with
  | zero => exact ⟨le_rfl, one_pos⟩
  | succ e ih =>
    have := ih (by omega); have B := B_pos M
    rw [running_succ m φ he, pow_succ]
    generalize floors M m φ _ i k = u
    have := Int.emod_nonneg u B.ne'; have := Int.emod_lt_of_pos u B
    constructor <;> nlinarith
/-- Equal results have equal running vectors. -/
theorem running_eq (h : result M m φ = result M m' φ') {e : ℕ} (he : e ≤ M.ℓ) : M.running m φ e = M.running m' φ' e := by
  induction he using Nat.decreasingInduction with
  | self =>
    funext i k
    exact low_digits (u := -_) (u' := -_) (running_range m φ le_rfl i k) (running_range m' φ' le_rfl i k)
      (by simpa [result, sub_eq_add_neg] using congrFun (congrFun h i) k)
  | of_succ e he ih =>
    funext i k
    have := congrFun (congrFun ih i) k
    change M.running m φ (e + 1) i k = M.running m' φ' (e + 1) i k at this
    rw [running_succ m φ he, running_succ m' φ' he] at this
    exact low_digits (running_range m φ he.le i k) (running_range m' φ' he.le i k) this
/-- And their floors agree modulo B. -/
theorem floors_mod (h : result M m φ = result M m' φ') (d i k) : floors M m φ d i k % M.B = floors M m' φ' d i k % M.B := by
  have B := B_pos M
  rcases d with ⟨d, hd⟩
  rcases (Nat.le_of_lt_succ hd).eq_or_lt with rfl | hd'
  · have := congrFun (congrFun h i) k
    change _ - _ * floors M m φ _ i k = _ - _ * floors M m' φ' _ i k at this
    rw [running_eq h le_rfl] at this
    exact congrArg (· % _) (mul_left_cancel₀ (by positivity) (sub_right_injective this))
  · have := running_succ m φ hd' i k
    rw [running_eq h hd', running_succ m' φ' hd', running_eq h hd'.le] at this
    exact (mul_left_cancel₀ (by positivity) (add_left_cancel this)).symm
theorem argument_congr {d : Fin (M.ℓ + 1)} (h : M.running m φ d = M.running m' φ d) : M.argument m φ d = M.argument m' φ d := by
  unfold Masked.argument
  split_ifs with hd
  · rw [h]
  · rwa [show M.ℓ = d by omega]
theorem running_congr {e : ℕ} (h : ∀ d : Fin (M.ℓ + 1), d.val < e → m d = m' d) : M.running m φ e = M.running m' φ e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    unfold Masked.running
    rw [ih fun d hd => h d (by omega)]
    split_ifs with hd
    · rw [h ⟨e, by omega⟩ (Nat.lt_succ_self _)]
    · rfl
theorem width_pos (hM : M.logB ≤ M.logq) (d) : 0 < M.width d := by
  unfold Masked.width
  split_ifs
  · exact_mod_cast Nat.div_pos (Nat.pow_le_pow_right two_pos hM) (Nat.two_pow_pos _)
  · exact pow_pos (B_pos M) _

/-! ## One encoding -/
theorem hint_eq {δ : ℕ} {W B u a a' : ℤ} (hW : 0 < W) (hB : 4 ≤ B) (ha : |a| ≤ W) (h' : HintExists δ W u a')
    (e : (u - a) / W % B = (u - a') / W % B) : hint W u a = hint W u a' := by
  have up : (u - a) / W ≤ u / W + 1 := by
    rw [← Int.add_mul_ediv_right _ _ hW.ne']; exact Int.ediv_le_ediv hW (by have := abs_le.1 ha; omega)
  have down : u / W + -1 ≤ (u - a) / W := by
    rw [← Int.add_mul_ediv_right _ _ hW.ne']; exact Int.ediv_le_ediv hW (by have := abs_le.1 ha; omega)
  have : |(u - a') / W - (u - a) / W| < B := by
    rw [floor_eq W u a', abs_lt]
    unfold way; rcases h' with h | ⟨-, h⟩ <;> rw [h] <;> split_ifs <;> omega
  unfold hint
  rw [sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (Int.ModEq.dvd e) this)]
theorem layerItems_eq (hM : M.logB ≤ M.logq) (hB : 2 ≤ M.logB) (t : TameFor M m) (h' : M.Hints m' φ)
    (h : result M m φ = result M m' φ) : layerItems M m φ = layerItems M m' φ := by
  unfold layerItems
  refine congrArg join (funext fun d => congrArg join (funext fun i => congrArg join (funext fun k => ?_)))
  have a := argument_congr (running_eq h (Nat.le_of_lt_succ d.2))
  have e := floors_mod h d i k
  simp only [floors, Digest.Poly.of_apply, a] at e
  unfold hintItems
  rw [a, hint_eq (width_pos hM d) (by exact_mod_cast Nat.pow_le_pow_right two_pos hB) (t d i k) (h' d i k) e]
theorem sameBody : SameBody := by
  rintro P K ⟨c, z, m1, m2⟩ ⟨_, _, m1', m2'⟩ hP b1 b2 t h' rfl rfl e1 e2
  have i1 := layerItems_eq hP.even.1.le b1 t.1 h'.1 ((middle_eq K _).symm.trans (e1.trans (middle_eq K _)))
  have i2 := layerItems_eq hP.even.2.1.le b2 t.2 h'.2 (by
    have := (stretch_eq K _).symm.trans (e2.trans (stretch_eq K _)); rwa [e1] at this)
  have : items P.tables K (c, z, m1, m2) = items P.tables K (c, z, m1', m2') := by
    simp only [items, items1, items2, e1]; rw [i1, i2]; rfl
  rw [State.encode, State.encode, encode_eq, encode_eq, this]

/-! ## The mirror -/
theorem Gives.bind {α β : Type} {a : StateM ℕ α} {f : α → StateM ℕ β} {p q} (ha : Gives a p) (hf : ∀ x, p x → Gives (f x) q) :
    Gives (a >>= f) q := fun N => hf _ (ha N) _
/-- What Cut with hints returns is a floor under a mask of size W at most, whose hint exists. -/
theorem hinted_mask (δ : ℕ) {ℓ : ℕ} (d : Fin (ℓ + 1)) {W : ℤ} (hW : 0 < W) (u : Vec n) : Gives (hinted δ d W u) fun v =>
    ∃ a : Vec n, ∀ i k, |a i k| ≤ W ∧ HintExists δ W (u i k) (a i k) ∧ (u i k - a i k) / W = v i k := fun N => by
  have := eachCoef_prop (p := fun i k v => v = u i k / W ∨ bucket δ W (u i k) < 32 ∧ v = u i k / W + way W (u i k))
    (f := fun i k => do
      let h ← if bucket δ W (u i k) < 32 then (hintTable (bucket δ W (u i k))).read else pure 0
      pure (u i k / W + way W (u i k) * h)) (fun i k M => by
      dsimp only
      split_ifs with h
      · have := hint_read_lt h M
        show u i k / W + way W (u i k) * (((hintTable _).read M).1 : ℕ) = _ ∨
          _ ∧ u i k / W + way W (u i k) * (((hintTable _).read M).1 : ℕ) = _
        generalize ((hintTable _).read M).1 = s at this
        interval_cases s <;> simp [h]
      · exact .inl (by show _ + _ * ((0 : ℕ) : ℤ) = _; simp)) N
  change ∀ i k, (hinted δ d W u N).1 i k = _ ∨ _ ∧ (hinted δ d W u N).1 i k = _ at this
  generalize (hinted δ d W u N).1 = v at this
  refine ⟨fun i => .of fun k => (u i k / W - v i k) * W, fun i k => ?_⟩
  have e : (u i k - (u i k / W - v i k) * W) / W = v i k := by
    rw [sub_eq_add_neg, ← neg_mul, Int.add_mul_ediv_right _ _ hW.ne']; ring
  simp only [Digest.Poly.of_apply, HintExists, hint, e, and_true]
  rcases this i k with h | ⟨b, h⟩
  · simp [h, hW.le]
  · rw [h]; unfold way; split_ifs <;> simp [b, abs_of_pos hW]
theorem mirror_layer (hM : M.logB ≤ M.logq) (φ : Blocks M.ℓ n) :
    Gives (M.digits (hinted M.step) φ) fun v => ∃ m, TameFor M m ∧ M.Hints m φ ∧ result M m φ = v := by
  let I (e : ℕ) (y : Vec n) := ∃ m, TameFor M m ∧ M.running m φ e = y ∧
    ∀ d : Fin (M.ℓ + 1), d.val < e → ∀ i k, HintExists M.step (M.width d) (M.argument m φ d i k) (m d i k)
  have step (d : Fin (M.ℓ + 1)) (m) (t : TameFor M m)
      (h : ∀ d' : Fin (M.ℓ + 1), d'.val < d → ∀ i k, HintExists M.step (M.width d') (M.argument m φ d' i k) (m d' i k)) :
      Gives (hinted M.step d (M.width d) (M.argument m φ d)) fun v => ∃ m', TameFor M m' ∧ M.running m' φ d = M.running m φ d ∧
        floors M m' φ d = v ∧
        ∀ d' : Fin (M.ℓ + 1), d'.val < d + 1 → ∀ i k, HintExists M.step (M.width d') (M.argument m' φ d' i k) (m' d' i k) := fun N => by
    obtain ⟨a, ha⟩ := hinted_mask M.step d (width_pos hM d) (M.argument m φ d) N
    have r {e : ℕ} (he : e ≤ d) : M.running (Function.update m d a) φ e = M.running m φ e :=
      running_congr fun d' hd => Function.update_of_ne (by rintro rfl; omega) ..
    refine ⟨Function.update m d a, fun d' i k => ?_, r le_rfl, ?_, fun d' hd i k => ?_⟩
    · by_cases e : d' = d
      · subst e; rw [Function.update_self]; exact (ha i k).1
      · rw [Function.update_of_ne e]; exact t d' i k
    · funext i k
      change (_ - Function.update m d a d i k) / _ = _
      rw [Function.update_self, argument_congr (r le_rfl)]; exact (ha i k).2.2
    · rw [argument_congr (r (by omega))]
      by_cases e : d' = d
      · subst e; rw [Function.update_self]; exact (ha i k).2.1
      · rw [Function.update_of_ne e]; exact h d' (by have := Fin.val_ne_of_ne e; omega) i k
  have key (e : ℕ) (he : e ≤ M.ℓ) : Gives (((List.finRange M.ℓ).take e).foldlM (init := (0 : Vec n)) fun y d => do
      let u ← hinted M.step d.castSucc (M.q / M.B : ℕ) fun i => .of fun k => (φ d i k - (M.q / M.B ^ (d.val + 1) : ℕ) * y i k) % M.q
      Pure.pure fun i => .of fun k => y i k + M.B ^ d.val * (u i k % M.B)) (I e) := by
    induction e with
    | zero => exact fun _ => ⟨0, fun d _ _ => by simpa using (width_pos hM d).le, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ e ih =>
      have he' : e < M.ℓ := he
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa), Option.toList_some, List.foldlM_append]
      simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, List.getElem_finRange, Fin.cast_mk]
      refine Gives.bind (ih he'.le) ?_
      rintro _ ⟨m, t, rfl, h⟩
      have := step ⟨e, by omega⟩ m t h
      simp only [Masked.width, Masked.argument, he', if_true, dif_pos] at this
      refine Gives.bind this ?_
      rintro _ ⟨m', t', r, rfl, h'⟩ _
      refine ⟨m', t', ?_, h'⟩
      funext i k
      exact (running_succ m' φ he' i k).trans (by rw [r]; rfl)
  have k := key M.ℓ le_rfl
  rw [List.take_of_length_le (by simp)] at k
  refine Gives.bind k ?_
  rintro _ ⟨m, t, rfl, h⟩
  have := step (Fin.last _) m t h
  simp only [Masked.width, Masked.argument, Fin.val_last, lt_irrefl, if_false, dif_neg, not_false_eq_true] at this
  refine Gives.bind this ?_
  rintro _ ⟨m', t', r, rfl, h'⟩ _
  exact ⟨m', t', fun d => h' d d.2, by unfold result; rw [r]; rfl⟩
theorem unread {α : Type} {a : StateM ℕ α} (i : Inj a) {L x N} (r : Reads a L x) (g : ∀ o ∈ L, Good o) (e : (a N).1 = x) :
    L.foldr put (a N).2 = N := i _ _ ((r g _).trans (Prod.ext e.symm rfl))
theorem mirror : Mirror := fun P K b hP hl h0 => by
  have hc : Inj (inOrder P.T fun _ => (fun s : ℕ => (s : ℤ) - 8) <$> P.tables.c.read) :=
    .inOrder fun _ => inj_shift (gauss_sum _ (by norm_num)) _
  have hz : Inj (eachCoef P.n0 fun _ _ => (fun s : ℕ => (s : ℤ) - P.Z) <$> P.tables.z.read) :=
    .inOrder fun _ => .inOrder fun _ => inj_shift (gauss_sum _ hP.table.2.2.le) _
  let C := (inOrder P.T fun _ => (fun s : ℕ => (s : ℤ) - 8) <$> P.tables.c.read : StateM ℕ _) (le b)
  let Z := (eachCoef P.n0 fun _ _ => (fun s : ℕ => (s : ℤ) - P.Z) <$> P.tables.z.read : StateM ℕ _) C.2
  let D := P.L1.digits (hinted P.L1.step) (K.K1.phase (low C.1) Z.1) Z.2
  let E := P.L2.digits (hinted P.L2.step) (K.K2.phase (low C.1) D.1) D.2
  obtain ⟨m1, t1, h1, e1⟩ := mirror_layer hP.even.1.le (K.K1.phase (low C.1) Z.1) Z.2
  obtain ⟨m2, t2, h2, e2⟩ := mirror_layer hP.even.2.1.le (K.K2.phase (low C.1) D.1) D.2
  let y : State P := (C.1, Z.1, m1, m2)
  have hy : Bounded y := ⟨abs_decode_c K b, abs_decode_z K b hP⟩
  have mid : y.middle K = D.1 := (middle_eq K y).trans e1
  have hints : none ∉ items P.tables K y := none_mem_items.2 ⟨h1, mid ▸ h2⟩
  have g := good_items hP hy hints
  simp only [items, List.forall_mem_append] at g
  have : (items P.tables K y).foldr put 0 = le b := by
    have h0 : E.2 = 0 := h0
    have u2 : (items2 K y).foldr put E.2 = D.2 := by
      have g2 := g.2.2.2
      rw [items2, mid] at g2 ⊢
      exact unread (inj_digits _ hP.digits.2.2.2 _ _) (reads_layer _ _ _) g2 e2.symm
    have u1 : (items1 K y).foldr put D.2 = Z.2 := unread (inj_digits _ hP.digits.2.2.1 _ _) (reads_layer _ _ _) g.2.2.1 e1.symm
    have uz : (zItems P.tables y).foldr put Z.2 = C.2 := unread hz (reads_z hy) g.2.1 rfl
    have uc : (cItems P.tables y).foldr put C.2 = le b := unread hc (reads_c hy) g.1 rfl
    rw [items, List.foldr_append, List.foldr_append, List.foldr_append, ← h0, u2, u1, uz, uc]
  refine ⟨y, hy, ⟨t1, t2⟩, ?_⟩
  rw [State.encode, encode_eq, if_neg hints, this, ← hl, if_pos (le_lt b), toLE_le]
end Vrf.Lattice.Altered
