import Vrf.Symmetric.Rows.Proof.AesByte
/-! # The plans are exact on bits -/
noncomputable section
namespace Vrf.Symmetric.Rows.Aes
open Vole Faest

abbrev Zeros (l : List F2) : Prop := ∀ c ∈ l, c = 0
theorem zeros_flat {n} {f : Fin n → List F2} : Zeros (flat f) ↔ ∀ i, Zeros (f i) := by
  simp only [Zeros, flat, List.mem_flatten, List.mem_ofFn]
  exact ⟨fun h i c hc => h c ⟨_, ⟨i, rfl⟩, hc⟩, fun h c ⟨_, ⟨i, e⟩, hc⟩ => h i c (e ▸ hc)⟩
theorem zeros_append {a b : List F2} : Zeros (a ++ b) ↔ Zeros a ∧ Zeros b := List.forall_mem_append
theorem length_flat {A : Type} {n m} {f : Fin n → List A} (h : ∀ i, (f i).length = m) : (flat f).length = n * m := by
  simp [flat, List.length_flatten, List.map_ofFn, Function.comp_def, h]
def at' (i : Fin 16) (t : Fin 4) : Fin 16 := Fin.ofNat 16 (4 * (i / 4) + (i + t) % 4)
def mixB (c : Fin 4 → ℕ) (b : Fin 16 → B8) (i : Fin 16) : B8 :=
  byte (c 0) * b (at' i 0) + byte (c 1) * b (at' i 1) + byte (c 2) * b (at' i 2) + byte (c 3) * b (at' i 3)
theorem mix_ofB {c : Fin 4 → ℕ} (hc : ∀ t, c t ∈ [1, 2, 3, 9, 11, 13, 14]) (b) : mix c (ofB ∘ b) = ofB ∘ mixB c b := funext fun i => by
  simp only [mix, Fin.sum_univ_four, Function.comp, scale_ofB (hc _), mixB, ofB_add]; rfl
theorem unmix_mix (s : State F2) : mix ![14, 11, 13, 9] (mix ![2, 3, 1, 1] s) = s := by
  choose b hb using fun i => ofB_surj (s i)
  obtain rfl : s = ofB ∘ b := (funext hb).symm
  rw [mix_ofB (by decide), mix_ofB (by decide)]
  refine funext fun i => congrArg ofB ?_
  have e : ∀ i t u, at' (at' i t) u = at' i (t + u) := by decide
  have e0 : ∀ i, at' i 0 = i := by decide
  have c : byte 1 = 1 ∧ byte 3 = byte 2 + 1 ∧ byte 9 = byte 2 ^ 3 + 1 ∧ byte 11 = byte 2 ^ 3 + byte 2 + 1 ∧
    byte 13 = byte 2 ^ 3 + byte 2 ^ 2 + 1 ∧ byte 14 = byte 2 ^ 3 + byte 2 ^ 2 + byte 2 := by decide +kernel
  simp only [mixB, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd, e0, c]
  generalize byte 2 = g, b i = x0, b (at' i 1) = x1, b (at' i 2) = x2, b (at' i 3) = x3
  grind
theorem add_self {ι κ : Type} (a b : ι → κ → F2) : a + b + b = a := by
  ext i j; simp only [Pi.add_apply]; generalize a i j = x, b i j = y; revert x y; decide
variable {k : ℕ → State F2} {R : ℕ} {w : ℕ → F2}
theorem down_up (r x) : down k R r (up k R r x) = x := funext fun i => by
  have e : ∀ i : Fin 16, 5 * (13 * i) = i := by decide
  simp only [down, up, add_right_comm _ (k (r + 1)), add_self]
  split <;> simp only [unmix_mix, e, (unaff_aff _).1]
theorem up_down (r x) : up k R r (down k R r x) = x :=
  (Function.LeftInverse.rightInverse_of_card_le (f := down k R r) (g := up k R r) (down_up r) le_rfl) x
theorem binv_state (x : State F2) : binv ∘ binv ∘ x = x := funext fun _ => binv_binv _
theorem run_add (m m' r x) : run R k (m + m') r x = run R k m' (r + m) (run R k m r x) := by
  induction m generalizing r x with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add, run, ih, run]; congr 1; omega
theorem layers_forces (l x r n) (h : Zeros (layers k R w l x r n).2) : (layers k R w l x r n).1 = run R k l.length r x := by
  induction l generalizing x r n with
  | nil => rfl
  | cons b l ih =>
    cases b
    · exact ih _ _ _ h
    · obtain ⟨h1, h2⟩ := zeros_append.1 h
      have : (fun i => hinted (x i) (grid w n 16 4 i)) = binv ∘ x := funext fun i => hinted_eq (ofFn_zero.1 (zeros_flat.1 h1 i))
      exact (ih _ _ _ h2).trans (by rw [this]; rfl)
/-- The checked layer holds exactly if the committed state is the true one. -/
theorem meet (p : Step) (r y t) : Zeros (flat fun i => pair (y i) (down k R (r + p.before.length)
    (if p.after then binv ∘ down k R (r + p.len - 1) t else t) i)) ↔ t = run R k (1 + p.after.toNat) (r + p.before.length) y := by
  rw [zeros_flat]; simp only [Zeros, pair_zero]; rw [← funext_iff]
  have one (r t) (y : State F2) : down k R r t = (fun i => binv (y i)) ↔ t = up k R r (binv ∘ y) :=
    ⟨fun h => by rw [← up_down (k := k) (R := R) r t, h]; rfl, fun h => by rw [h, down_up]; rfl⟩
  rw [one]
  cases h : p.after
  · rfl
  · simp only [if_true, Step.len, h, Bool.toNat_true, run, show r + (p.before.length + 1 + 1) - 1 = r + p.before.length + 1 by omega]
    rw [← one (r + p.before.length + 1)]
    exact ⟨fun h => by rw [← h]; exact (binv_state _).symm, fun h => by rw [h]; exact binv_state _⟩
theorem run_len (p : Step) (r x) : run R k p.len r x = run R k (1 + p.after.toNat) (r + p.before.length) (run R k p.before.length r x) := by
  rw [← run_add, Step.len, add_assoc]
theorem encrypt_forces (a l x r n) (h : Zeros (encrypt k R w a l x r n).2) :
    (encrypt k R w a l x r n).1 = run R k (l.map Step.len).sum r x := by
  induction l generalizing x r n with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨h, h3⟩ := zeros_append.1 h
    obtain ⟨h1, h2⟩ := zeros_append.1 h
    refine (ih _ _ _ h3).trans ?_
    rw [List.map_cons, List.sum_cons, run_add, run_len, ← layers_forces _ _ _ _ h1, ← (meet p r _ _).1 h2]
theorem len_pos (p : Step) : 0 < p.len := by unfold Step.len; omega
theorem encrypt_last (z : State F2) (l x r n) (ne : l ≠ []) (e : r + (l.map Step.len).sum = R) : (encrypt k R w (some z) l x r n).1 = z := by
  induction l generalizing x r n with
  | nil => exact (ne rfl).elim
  | cons p l ih =>
    cases l with
    | nil => simp only [encrypt, Option.filter, show r + p.len = R by simpa using e, decide_true, if_true, Option.getD_some]
    | cons q l => rw [encrypt]; dsimp only; exact ih _ (r + p.len) _ (List.cons_ne_nil _ _) (by simpa [add_assoc] using e)

/-! ## The honest wires -/
/-- The wires from n on hold the list l. -/
def Has (w : ℕ → F2) (n : ℕ) (l : List F2) : Prop := ∀ i < l.length, w (n + i) = l.getD i 0
theorem has_append {n a b} : Has w n (a ++ b) ↔ Has w n a ∧ Has w (n + a.length) b := by
  refine ⟨fun h => ⟨fun i hi => (h i (by simp; omega)).trans (List.getD_append _ _ _ _ hi), fun i hi => ?_⟩, fun h i hi => ?_⟩
  · rw [add_assoc, h _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  · by_cases c : i < a.length
    · rw [List.getD_append _ _ _ _ c, h.1 i c]
    · rw [List.getD_append_right _ _ _ _ (by omega), ← h.2 _ (by simp at hi; omega)]; congr 1; omega
theorem has_ofFn {n m} {f : Fin m → F2} (h : Has w n (List.ofFn f)) (i : Fin m) : w (n + i) = f i := (h i (by simp)).trans (by simp)
theorem has_flat {n m a} {f : Fin n → List F2} (hl : ∀ i, (f i).length = m) (h : Has w a (flat f)) (i) : Has w (a + m * i.val) (f i) := by
  induction n generalizing a with
  | zero => exact i.elim0
  | succ n ih =>
    rw [flat, List.ofFn_succ, List.flatten_cons, has_append, hl] at h
    cases i using Fin.cases with
    | zero => exact h.1
    | succ i => have := ih (fun _ => hl _) h.2 i; rwa [Fin.val_succ, Nat.mul_succ, add_comm (m * _), ← add_assoc]
theorem has_spell {n m a} {s : Fin n → Fin m → F2} (h : Has w a (spell s)) : grid w a n m = s :=
  funext fun i => funext fun j => has_ofFn (has_flat (fun _ => List.length_ofFn) h i) j
theorem length_spell {n m} (s : Fin n → Fin m → F2) : (spell s).length = n * m := length_flat fun _ => List.length_ofFn
theorem length_hints (l x r) : (hints R k l x r).length = 64 * l.count true := by
  induction l generalizing x r with
  | nil => rfl
  | cons b l ih => cases b <;> simp [hints, ih, length_spell]; omega
theorem layers_honest (l x r n) (h : Has w n (hints R k l x r)) : Zeros (layers k R w l x r n).2 := by
  induction l generalizing x r n with
  | nil => exact fun _ h => nomatch h
  | cons b l ih =>
    cases b
    · exact ih _ _ _ h
    · obtain ⟨h1, h2⟩ := has_append.1 h
      simp only [layers, has_spell h1, Function.comp, hinted_hint]
      exact zeros_append.2 ⟨zeros_flat.2 fun i => ofFn_zero.2 (half_binv _), ih _ _ _ (by rwa [if_pos rfl, length_spell] at h2)⟩
theorem encrypt_honest (a : Option (State F2)) (l x r n) (ha : ∀ z ∈ a, r + (l.map Step.len).sum = R ∧ z = run R k (l.map Step.len).sum r x)
    (h : Has w n (trace R k a.isSome l x r)) : Zeros (encrypt k R w a l x r n).2 := by
  induction l generalizing x r n with
  | nil => exact fun _ h => nomatch h
  | cons p l ih =>
    obtain ⟨h, h3⟩ := has_append.1 h
    obtain ⟨h1, h2⟩ := has_append.1 h
    have e : (a.filter fun _ => r + p.len = R).getD (grid w n 16 8) = run R k p.len r x ∧
        (if (a.filter fun _ => r + p.len = R).isSome then n else n + 128) =
          n + (if a.isSome ∧ r + p.len = R then [] else spell (run R k p.len r x)).length := by
      by_cases c : a.isSome ∧ r + p.len = R
      · obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 c.1
        obtain ⟨e, rfl⟩ := ha z rfl
        have : (l.map Step.len).sum = 0 := by simp only [List.map_cons, List.sum_cons] at e; omega
        simp [Option.filter, c.2, this]
      · rw [if_neg c] at h1
        have : (a.filter fun _ => r + p.len = R) = none := by cases a <;> simp_all
        simp [this, has_spell h1, c, length_spell]
    simp only [encrypt, e.1, e.2]
    have y := layers_honest _ _ _ _ h2
    refine zeros_append.2 ⟨zeros_append.2 ⟨y, (meet p r _ _).2 ?_⟩, ih _ _ _ (fun z hz => ?_) ?_⟩
    · rw [layers_forces _ _ _ _ y, run_len]
    · simpa only [List.map_cons, List.sum_cons, run_add, add_assoc] using ha z hz
    · rwa [List.length_append, length_hints, ← add_assoc] at h3
theorem length_trace (g l x r) (ne : l ≠ []) (e : r + (l.map Step.len).sum = R) : (trace R k g l x r).length = cost g l := by
  induction l generalizing x r with
  | nil => exact (ne rfl).elim
  | cons p l ih =>
    cases l with
    | nil => cases g <;> simp [trace, cost, length_hints, length_spell, show r + p.len = R by simpa using e]
    | cons q l =>
      have := len_pos q
      simp only [List.map_cons, List.sum_cons] at e
      rw [trace, List.length_append, ih _ _ (List.cons_ne_nil _ _) (by simp; omega), if_neg (by omega)]
      cases g <;> simp [cost, length_hints, length_spell]; omega

/-! ## The schedule -/
theorem words_eq {key : ℕ → F2} {a} (h : Zeros (keyChecks w key a)) (i) (hi : i < 44) :
    words 4 key (fun j _ => grid w (a + 32 * j) 4 8) i = words 4 key (fun _ t => binv ∘ t) i := by
  induction i using Nat.strong_induction_on with | _ i ih =>
  rw [words, words.eq_1 _ _ fun _ t => binv ∘ t]
  split
  · rfl
  · rw [ih (i - 4) (by omega) (by omega)]; dsimp only; rw [← ih (i - 1) (by omega) (by omega)]
    split
    · refine congrArg _ (funext fun b => congrArg (aff · + _ + _) ?_)
      have := (pair_zero _ _).1 (zeros_flat.1 (zeros_flat.1 h ⟨i / 4 - 1, by omega⟩) b)
      have e : ∀ b : Fin 4, (Fin.ofNat 16 (12 + b.val)).val / 4 = 3 ∧ Fin.ofNat 4 (Fin.ofNat 16 (12 + b.val)).val = b := by decide
      simp only [wiredKeys, keys, e, show 4 * (i / 4 - 1) + 3 = i - 1 by omega] at this
      exact this
    · rfl
theorem keys_forces {key : ℕ → F2} {a} (h : Zeros (keyChecks w key a)) {r} (hr : r ≤ 10) : wiredKeys w key a r = plainKeys 4 key r :=
  funext fun i => congrFun (words_eq h _ (by omega)) _
theorem length_keyTrace (key) : (keyTrace key).length = 320 := length_flat (m := 32) fun _ => length_spell _
theorem keys_honest {key : ℕ → F2} {a} (h : Has w a (keyTrace key)) : Zeros (keyChecks w key a) := by
  have g := fun j => has_spell (has_flat (m := 32) (fun _ => length_spell _) h j)
  have e : ∀ b : Fin 4, (Fin.ofNat 16 (12 + b.val)).val / 4 = 3 ∧ Fin.ofNat 4 (Fin.ofNat 16 (12 + b.val)).val = b := by decide
  have W (i) (hi : i < 44) : words 4 key (fun j _ => grid w (a + 32 * j) 4 8) i = words 4 key (fun _ t => binv ∘ t) i := by
    induction i using Nat.strong_induction_on with | _ i ih =>
    rw [words, words.eq_1 _ _ fun _ t => binv ∘ t]
    split
    · rfl
    · rw [ih (i - 4) (by omega) (by omega)]; dsimp only; rw [ih (i - 1) (by omega) (by omega)]
      split
      · have := g ⟨i / 4 - 1, by omega⟩
        simp only [plainKeys, keys, e, show 4 * (i / 4 - 1) + 3 = i - 1 by omega] at this
        rw [this]; rfl
      · rfl
  refine zeros_flat.2 fun j => zeros_flat.2 fun b => (pair_zero _ _).2 ?_
  rw [g j]; simp only [wiredKeys, plainKeys, keys, e]; rw [W _ (by omega)]
end Vrf.Symmetric.Rows.Aes
