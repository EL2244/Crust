import SecretSBoxes.Scheme.Format.Coins
import SecretSBoxes.Scheme.Format.Programs
import SecretSBoxes.Scheme.PseudorandomSum

/-!
# A pseudorandom lookup matrix (Lemma 7.6, first half)

Each column gets its own pointers, and each row gets fresh tables. A row looks uniform even given the pointers, and with the
pointers a circuit can make the other rows itself. So the rows can be replaced by uniform strings one at a time.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Scheme
open Complexity Cryptography Fintype

/-- The hybrid argument for strings that share their public part (Fact 6.3). -/
theorem fresh_keys_look_uniform {A Key Y : Type} [Bits A] [Bits Y] [Finite Y] [Nonempty Y] {μ : Law A} {keys : Law Key}
    {G : Key → A → Y} {S c : ℕ} {ε : ℝ} (one : PseudorandomGiven ((μ.prod keys).map fun ω => (ω.1, G ω.2 ω.1)) S ε)
    (small : ∀ k, HasCirc (G k) c) (n S' : ℕ) (room : S' + n * c ≤ S) :
    ((μ.prod (keys.iid (Fin n))).map fun ω => (ω.1, fun r => G (ω.2 r) ω.1)) ≈[S', n * ε] μ.prod ((unif Y).iid (Fin n)) := by
  induction n generalizing S' with
  | zero =>
    rw [Nat.cast_zero, zero_mul ε]
    refine Indist.of_eq (Law.ext' fun φ => ?_)
    simp only [Law.ex_map, Law.ex_prod]
    refine Law.ex_congr μ fun a => ?_
    have empty (y : Fin 0 → Y) : φ (a, y) = φ (a, Fin.elim0) := by rw [Subsingleton.elim y Fin.elim0]
    exact ((Law.ex_congr (keys.iid (Fin 0)) fun _ => empty _).trans (Law.ex_const _ _)).trans
      ((Law.ex_congr ((unif Y).iid (Fin 0)) empty).trans (Law.ex_const _ _)).symm
  | succ n others =>
    rw [Nat.succ_mul] at room
    have prepend : IsProj fun v : (A × (Fin n → Y)) × Y => (v.1.1, (Fin.cons v.2 v.1.2 : Fin (n + 1) → Y)) :=
      IsProj.id.fst.fst.prodMk
        (IsProj.cons (b := fun v : (A × (Fin n → Y)) × Y => v.2) (w := fun v => v.1.2) IsProj.id.snd IsProj.id.fst.snd)
    have later := Indist.bind keys fun k => (others (S' + c) (by omega)).map
      (f := fun v => (v.1, (Fin.cons (G k v.1) v.2 : Fin (n + 1) → Y)))
      (((small k).comp_proj IsProj.id.fst).share (prepend.hasCirc (s := 0))) le_rfl
    have first := Indist.bind ((unif Y).iid (Fin n)) fun rest => (Indist.mono one (s' := S') (by omega) le_rfl).map_proj
      (f := fun v => (v.1, (Fin.cons v.2 rest : Fin (n + 1) → Y))) (.prodMk IsProj.id.fst (.cons IsProj.id.snd (.const _)))
    refine ((((Indist.of_eq ?_).trans later).trans (.of_eq ?_)).trans (first.trans (.of_eq ?_))).mono le_rfl
      (le_of_eq (by push_cast; ring))
    all_goals
      refine Law.ext' fun φ => ?_
      simp only [Law.iid, Law.pi_finCons (n := n), Law.ex_map, Law.ex_bind, Law.ex_prod, Law.ex_const]
      rw [Law.ex_comm]
    · refine Law.ex_congr _ fun k => Law.ex_congr _ fun a => Law.ex_congr _ fun rest => ?_
      exact congrArg (fun y => φ (a, y)) (funext (Fin.cases rfl fun _ => rfl))
    · exact (Law.ex_congr _ fun a => Law.ex_comm _ _ _).trans (Law.ex_comm _ _ _)
    · exact Law.ex_congr _ fun a => Law.ex_comm _ _ _

variable {I : Type} [Fintype I] {K z : ℕ}

/-- With the tables wired in, `m` values are cheap to compute. -/
theorem lookupSum_circuit {m : ℕ} (T : I → Str z → F2) (products : card I ≤ m) (factors : K ≤ m) (entries : 2 ^ z ≤ m)
    (large : 4 ≤ m) : HasCirc (fun (p : Fin m → I → Fin K → Str z) α => lookupSum T (p α)) (m ^ 6) := by
  have lookup (α i a) := (HasCirc.table (T i)).comp (wires fun p : Fin m → I → Fin K → Str z => p α i a)
  refine (HasCirc.pi_const fun α => HasCirc.sum Finset.univ fun i _ => .prod Finset.univ fun a _ => lookup α i a).mono ?_
  have short : z ≤ m := Nat.lt_two_pow_self.le.trans entries
  have one_le (k : ℕ) : 1 ≤ m ^ k := Nat.one_le_pow _ _ (by omega)
  calc _ = m * (card I * (K * (2 ^ z * (z + 2) + 1) + 1)) := by simp
    _ ≤ m * (m * (m * (m * (m + m) + m ^ 2) + m ^ 3)) := by gcongr <;> first | omega | apply one_le
    _ = m ^ 5 * 4 := by ring
    _ ≤ m ^ 5 * m := Nat.mul_le_mul_left _ large

/-- Some of the columns of a uniform matrix form a uniform matrix. -/
theorem law_some_columns {A R C : Type} [Finite A] [Finite R] [Finite C] (row : A × A ≃ R) (column : A ↪ C) :
    (law fun (y : R → C → F2) (q : A × A × A) => y (row (q.1, q.2.1)) (column q.2.2)) = unif (A × A × A → F2) := by
  have onto : Function.Surjective fun (y : R → C → F2) (q : A × A × A) => y (row (q.1, q.2.1)) (column q.2.2) := fun y =>
    ⟨fun r => Function.extend column (fun x => y ((row.symm r).1, (row.symm r).2, x)) 0, by
      simp [column.injective.extend_apply]⟩
  exact law_of_surjective
    (AddMonoidHom.mk' (fun (y : R → C → F2) (q : A × A × A) => y (row (q.1, q.2.1)) (column q.2.2)) fun _ _ => rfl) onto

/-- A pseudorandom matrix of such sums, in the format of Definition 6.11. -/
theorem lookupMatrix_of_law {Ω : Type} {n L : ℕ} (μ : Law Ω) (pointers : Ω → Str n → I → Fin K → Str z)
    (tables : Ω → Str n × Str n → I → Str z → F2) (few : card I ≤ 2 ^ z)
    (secure : (μ.map fun ω (q : Str n × Str n × Str n) => lookupSum (tables ω (q.1, q.2.1)) (pointers ω q.2.2))
      ≈[2 ^ L, 1 / 2 ^ (L + 1)] unif (Str n × Str n × Str n → F2)) : Generic.LookupMatrix n K z z L := by
  obtain ⟨r, draw, -, secure⟩ := exists_pseudorandom secure
  obtain ⟨term⟩ : Nonempty (Fin (card I) ≃ I) := ⟨(equivFin I).symm⟩
  have same (X : Fin (r + 1) → Str n × Str n × Str n → F2)
      (entries : ∀ k q, X k q = ∑ i, ∏ c, tables (draw k) (q.1, q.2.1) (term i) (pointers (draw k) q.2.2 (term i) c)) :
      Generic.Pseudorandom (ι := Str n × Str n × Str n) X (2 ^ L) (Generic.inv L) := by
    obtain rfl : X = fun k q => lookupSum (tables (draw k) (q.1, q.2.1)) (pointers (draw k) q.2.2) := funext₂ fun k q =>
      (entries k q).trans (term.sum_comp fun i => ∏ c, tables (draw k) (q.1, q.2.1) i (pointers (draw k) q.2.2 i c))
    exact secure
  exact ⟨r, card I, fun k i x => pointers (draw k) x (term i), fun _ _ _ _ => 0,
    fun k i a o => tables (draw k) (a, o) (term i), fun _ (y : Str K) => (∏ c, y c : F2), few,
    same _ fun k q => xor_eq_sum (card I) fun i =>
      ∏ c, tables (draw k) (q.1, q.2.1) (term i) (pointers (draw k) q.2.2 (term i) c)⟩

/-- A pseudorandom sum with enough values gives a lookup matrix with `2 ^ (2 n)` rows and `2 ^ n` columns. -/
theorem PseudorandomSum.lookupMatrix {n m L L' : ℕ} (sum : PseudorandomSum K z m L') (rows : 2 ^ n * 2 ^ n ≤ m)
    (short : 2 ^ z ≤ m) (factors : K ≤ m) (large : 4 ≤ m) (level : 2 ^ (L + 1) * m ^ 7 ≤ 2 ^ L') :
    Generic.LookupMatrix n K z z L := by
  obtain ⟨I, _, pointers, tables, few, secure⟩ := sum
  obtain ⟨column⟩ : Nonempty (Str n ↪ Fin m) := Function.Embedding.nonempty_of_card_le <| by
    rw [card_word, card_fin]
    exact (Nat.le_mul_self _).trans rows
  obtain ⟨R, R_le, ⟨row⟩⟩ : ∃ R ≤ m, Nonempty (Str n × Str n ≃ Fin R) :=
    ⟨_, rows, ⟨equivFinOfCardEq (by rw [card_prod, card_word])⟩⟩
  have size : 2 ^ L + R * m ^ 6 ≤ 2 ^ L' := calc
    _ ≤ 2 ^ L * m ^ 7 + 2 ^ L * (m * m ^ 6) := Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
        ((Nat.mul_le_mul_right _ R_le).trans (Nat.le_mul_of_pos_left _ L.two_pow_pos))
    _ = 2 ^ (L + 1) * m ^ 7 := by ring
    _ ≤ _ := level
  have advantage : (R * (1 / 2 ^ L') : ℝ) ≤ 1 / 2 ^ (L + 1) := by
    have few_rows := (Nat.mul_le_mul_left (2 ^ (L + 1)) (R_le.trans (Nat.le_self_pow (n := 7) (by omega) m))).trans level
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).2 few_rows
  have all_rows := fresh_keys_look_uniform (μ := pointers) (keys := tables) (G := fun T p α => lookupSum T (p α)) secure
    (fun T => lookupSum_circuit T (few.trans short) factors short large) R (2 ^ L) size
  have matrix := ((all_rows.mono le_rfl advantage).map_proj (f := Prod.snd) IsProj.id.snd).map_proj
    (f := fun (y : Fin R → Fin m → F2) (q : Str n × Str n × Str n) => y (row (q.1, q.2.1)) (column q.2.2)) (by fun_prop)
  rw [Law.prod_map_snd, ← unif_fun, unif_map, law_some_columns, Law.map_map, Law.map_map] at matrix
  exact lookupMatrix_of_law (pointers.prod (tables.iid (Fin R))) (fun ω x => ω.1 (column x)) (fun ω r => ω.2 (row r)) few matrix

end SecretSBoxes.Scheme
