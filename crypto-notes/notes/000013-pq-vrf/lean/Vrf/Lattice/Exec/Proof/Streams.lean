import Vrf.Lattice.Exec.Statement
/-! # Draws from the first bytes of a stream -/
namespace Vrf.Lattice.Exec
open Common (Bytes)
variable {P : Params} {H : Hash} {g : Bytes → P.Stream} {L : ℕ}

/-- `t` begins `s`. -/
def Begins (t : ByteArray) (s : Stream L) : Prop := t.size ≤ L ∧ ∀ (i : Fin L) (h : i.val < t.size), t[i.val].toFin = s i
theorem ask_begins (hs : Serves P H g) {x n t} (h : ask P H x n = some t) : t.size = n ∧ Begins t (g x) := by
  simp only [ask] at h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  exact ⟨c.1, c.1.trans_le c.2, hs x n⟩
theorem word_pad {t} {s : Stream L} (h : Begins t s) {start size L' : ℕ} (h1 : start + size ≤ t.size) (h2 : t.size ≤ L') :
    word (pad t L') start size = word s start size := by
  unfold word; congr 2; funext k
  have := k.2; have := h.1
  rw [dif_pos (by omega), dif_pos (by omega), pad, dif_pos (by simp only; omega), ← h.2 ⟨start + k, by omega⟩ (by simp only; omega)]
theorem tries_pad {t} {s : Stream L} (h : Begins t s) (start M : ℕ) : tries (pad t t.size) start M <+: tries s start M := by
  simp only [tries]
  generalize (bits M + 7) / 8 = w
  have e : (List.range ((t.size - start) / w)).map (fun i => word (pad t t.size) (start + w * i) w % 2 ^ bits M) =
      (List.range ((t.size - start) / w)).map fun i => word s (start + w * i) w % 2 ^ bits M := by
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    have hw : 0 < w := Nat.pos_of_ne_zero fun e => by simp [e] at hi
    have := (Nat.le_div_iff_mul_le hw).1 (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul, mul_comm] at this
    rw [word_pad h (by omega) le_rfl]
  rw [e]
  refine List.IsPrefix.map _ ?_
  rw [List.prefix_iff_eq_take, List.take_range, List.length_range,
    min_eq_left (Nat.div_le_div_right (Nat.sub_le_sub_right h.1 _))]
theorem draws_eq {t} {s : Stream L} (h : Begins t s) {start M n a} (e : draws t start M n = some a) {i : ℕ} (hi : i < n) :
    viewN a i = uniform s start M i := by
  simp only [draws] at e
  split_ifs at e with c
  obtain rfl := Option.some.inj e
  obtain ⟨l, hl⟩ := (tries_pad h start M).filter (· < M)
  simp only [List.size_toArray] at c
  simp only [viewN, uniform, ← hl]
  rw [List.getD_append _ _ _ _ (by omega)]
  simp [Array.getD_eq_getD_getElem?]
theorem Vec.of_congr {n k : ℕ} {f f' : ℕ → ℤ} (h : ∀ i < k + 256 * n, f i = f' i) : Vec.of n f k = Vec.of n f' k := by
  funext i; ext u; exact h _ (by have := i.2; have := u.2; omega)
theorem Blocks.of_congr {r n k : ℕ} {f f' : ℕ → ℤ} (h : ∀ i < k + 256 * n * r, f i = f' i) : Blocks.of r n f k = Blocks.of r n f' k := by
  funext a; refine Vec.of_congr fun i hi => h _ ?_
  have := Nat.mul_le_mul_left (256 * n) (Nat.succ_le_of_lt a.2)
  rw [Nat.mul_succ] at this; omega
theorem matrix_eq (hs : Serves P H g) {x r n n' q a} (h : matrix P H x r n n' q = some a) :
    viewMat r n n' a = Mat.draw r n n' q (g x) := by
  simp only [matrix, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, h⟩ := h
  funext b i
  refine Vec.of_congr fun j hj => draws_eq (ask_begins hs ht).2 h (hj.trans_le ?_)
  have h1 : n * b + i + 1 ≤ n * r := by
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt b.2); have := i.2
    rw [Nat.mul_succ] at *; omega
  have := Nat.mul_le_mul_left (256 * n') h1
  rw [Nat.mul_succ, ← mul_assoc] at this; exact this
theorem shared_eq (hs : Serves P H g) {A} (h : shared P H = some A) :
    A = Shared.draw P fun i => g (xofIn P 0 [Fin.ofNat 256 (i.val + 1)]) := by
  simp only [shared, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a1, h1, a2, h2, a3, h3, a4, h4, a5, h5, a6, h6, rfl⟩ := h
  rw [matrix_eq hs h1, matrix_eq hs h2, matrix_eq hs h3, matrix_eq hs h4, matrix_eq hs h5, matrix_eq hs h6]
  rfl
theorem sign_eq (u : ℕ) : sign u = (-1) ^ u := by
  unfold sign; split_ifs with h
  · rw [(Nat.even_iff.2 h).neg_one_pow]
  · rw [(Nat.odd_iff.2 (by omega)).neg_one_pow]
theorem fixedWeight_pad {t} {s : Stream L} (h : Begins t s) (n w start : ℕ) (hn : start + 24 * n ≤ t.size) :
    fixedWeight (pad t t.size) n w start = Lattice.fixedWeight s n w start := by
  induction n generalizing w start with
  | zero => rfl
  | succ n ih =>
    simp only [fixedWeight, Lattice.fixedWeight]
    rw [word_pad h (by omega) le_rfl, sign_eq, ih _ _ (by omega), ih _ _ (by omega)]
theorem secretsOf_congr {w w' f f' : ℕ → ℤ} (hw : w = w') (h : ∀ i < ternaries P, f i = f' i) : secretsOf P w f = secretsOf P w' f' := by
  subst hw
  simp only [secretsOf, Secrets.mk.injEq, true_and]
  unfold ternaries at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact Vec.of_congr fun i hi => h i (by omega)
    | exact Blocks.of_congr fun i hi => h i (by
        simp only [mul_assoc, mul_comm P.n1 P.L1.ℓ, mul_comm P.n2 P.L2.ℓ, mul_comm P.n6 P.r6] at hi; omega)
theorem secrets_eq (hs : Serves P H g) {seed S} (h : secrets P H seed = some S) : S = Secrets.draw P (g (xofIn P 1 seed)) := by
  simp only [secrets, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨t, ht, f, hf, rfl⟩ := h
  obtain ⟨e, b⟩ := ask_begins hs ht
  rw [fixedWeight_pad b _ _ _ (by rw [e, Params.afterWeight]; omega)]
  refine secretsOf_congr (f' := ternary _ P.afterWeight) (funext fun i => ?_) fun i hi => by rw [draws_eq b hf hi, ternary]
  simp [Array.getD_eq_getD_getElem?]
theorem inputVec_eq (hs : Serves P H g) {pk x b} (h : inputVec P H pk x = some b) :
    b.view = Lattice.inputVec P (g (hashIn P pk x 0 [])) := by
  simp only [inputVec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨t, ht, d, hd, rfl⟩ := h
  exact Vec.of_congr (k := 0) fun i hi => draws_eq (ask_begins hs ht).2 hd (by simpa using hi)
theorem challenge_eq (hs : Serves P H g) {pk x m ch} (h : challenge (P := P) H pk x m = some ch) (j : Fin P.T) :
    ch[j] = Lattice.challenge (g (hashIn P pk x 1 m)) j := by
  simp only [challenge, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨e, b⟩ := ask_begins hs ht
  have := j.2
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, Lattice.challenge]
  rw [word_pad b (by omega) b.1]
theorem out_eq (hs : Serves P H g) {pk x w o} (h : out (P := P) H pk x w = some o) :
    o.get = output (g (hashIn P pk x 2 (digits P w))) := by
  simp only [out, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨e, b⟩ := ask_begins hs ht
  funext i
  have := i.2
  refine (Vector.getElem_ofFn i.2).trans ?_
  simp only [output]
  rw [word_pad b (by omega) b.1]
theorem coin_pad {t} {s : P.Stream} (h : Begins t s) {i} (hi : P.coin * (i + 1) ≤ t.size) : coin P (pad t _) i = coin P s i :=
  word_pad h hi h.1
theorem ncard_getD (θ : List ℕ) (h : ℕ) : {i | h < θ.getD i 0}.ncard = θ.countP (h < ·) := by
  have : {i | h < θ.getD i 0} = ↑((Finset.range θ.length).filter fun i => h < θ.getD i 0) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range, iff_and_self]
    intro hi; by_contra c
    rw [List.getD_eq_default _ _ (by omega)] at hi; omega
  rw [this, Set.ncard_coe_finset, Finset.card_filter]
  clear this
  induction θ with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, Finset.sum_range_succ', List.countP_cons, ← ih]; simp
theorem gauss_eq {ν : ℝ} {θ : List ℕ} (h : ∀ i, threshold P ν (i + 1) = θ.getD i 0) (u : ℕ) : gauss θ u = gaussOf P ν u := by
  have : {i | 1 ≤ i ∧ u / 2 < threshold P ν i} = Nat.succ '' {i | u / 2 < θ.getD i 0} := by
    ext i; constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact ⟨j, by rwa [h] at h2, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by rwa [Nat.succ_eq_add_one, h]⟩
  rw [gaussOf, this, Set.ncard_image_of_injective _ Nat.succ_injective, ncard_getD, gauss, sign_eq]
@[simp] theorem view_store (y : State P) : (store y).view = y := by simp [store, Stored.view]
theorem drawState_eq {T : Lits} (hT : T.Ok P) {t} {s : P.Stream} (h : Begins t s) (hi : P.coin * P.draws ≤ t.size) :
    (drawState T (pad t _)).view = Lattice.drawState P s := by
  have c (i : ℕ) (l : i < P.draws) : coin P (pad t _) i = coin P s i := coin_pad h ((Nat.mul_le_mul_left _ l).trans hi)
  unfold Params.draws at c
  simp only [drawState, view_store, Lattice.drawState, gauss_eq hT.2.1, gauss_eq hT.2.2]
  have e1 : 512 * (P.L1.ℓ + 1) * P.n1 = 512 * ((P.L1.ℓ + 1) * P.n1) := mul_assoc ..
  have e2 (a b : ℕ) : 256 * a * b = 256 * (b * a) := by ring
  simp only [Prod.mk.injEq]
  refine ⟨funext fun j => ?_, Vec.of_congr fun i l => ?_, Blocks.of_congr fun i l => ?_, Blocks.of_congr fun i l => ?_⟩
  · have := j.2; rw [c _ (by omega)]
  · rw [c _ (by omega)]
  · rw [e2] at l; rw [c _ (by omega), c _ (by omega)]
  · rw [e2] at l; rw [c _ (by omega), c _ (by omega)]
end Vrf.Lattice.Exec
