import Standards.Rfc8554.Lemmas
import Standards.Rfc8554.Requirements

/-! Key generation, the state of an LMS key, and Appendices A and C. -/
namespace Standards.Rfc8554

private theorem ofFnM_eq_some {α : Type} {k : Nat} {f : Fin k → Option α} {v : Vector α k} :
    Vector.ofFnM f = some v ↔ ∀ i, f i = some v[i] := by
  induction k with
  | zero => simp [Vector.ofFnM_zero, Vector.eq_empty (xs := v)]
  | succ k ih =>
    obtain ⟨v, a, rfl⟩ := v.exists_push
    simp only [Vector.ofFnM_succ, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, ih]
    constructor
    · rintro ⟨_, h, _, h', e⟩ i
      rw [← e]
      induction i using Fin.lastCases <;> simp [h, h']
    · exact fun h => ⟨v, fun i => by simpa using h i.castSucc, a, by simpa using h (.last k), rfl⟩

private theorem foldlM_take {σ : Type} {k : Nat} (s : Nat → σ) (f : σ → Fin k → Option σ)
    (step : ∀ i : Fin k, f (s i) i = some (s (i + 1))) (j : Nat) (hj : j ≤ k) :
    ((List.finRange k).take j).foldlM f (s 0) = some (s j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.take_succ_eq_append_getElem (by simpa), List.foldlM_append, ih (by omega)]
    simpa using step ⟨j, hj⟩

/-- Algorithm 0 succeeds if and only if every draw does, and the draws are the array `x`. -/
theorem LMOTS.generatePrivateKey_eq_some [LMOTS.ParameterSet] {I q random sk} :
    LMOTS.generatePrivateKey I q random = some sk ↔ sk.I = I ∧ sk.q = q ∧ ∀ i, random i = some sk.x[i] := by
  simp only [LMOTS.generatePrivateKey, Option.bind_eq_bind, Option.bind_eq_some_iff, ofFnM_eq_some, Option.pure_def,
    Option.some.injEq]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ ⟨rfl, rfl, h⟩, fun ⟨a, b, h⟩ => ⟨_, h, by subst a b; rfl⟩⟩

namespace LMS
open LMOTS (n p)
variable [P : ParameterSet] [O : LMOTS.ParameterSet]

/-- A new key has `q = 0`, and its one-time keys have the identifiers of their places. -/
theorem generatePrivateKey_eq_some {random : Random} {sk} : generatePrivateKey random = some sk ↔
    random.I = some sk.I ∧ sk.q = 0 ∧ sk.Identified ∧ ∀ q i, random.x q i = some sk.OTS_PRIV[q].x[i] := by
  simp only [generatePrivateKey, Option.bind_eq_bind, Option.bind_eq_some_iff, ofFnM_eq_some, Option.pure_def,
    Option.some.injEq, LMOTS.generatePrivateKey_eq_some, PrivateKey.Identified]
  constructor
  · rintro ⟨I, hI, v, hv, rfl⟩
    exact ⟨hI, rfl, fun q hq => ⟨(hv ⟨q, hq⟩).1, congrArg Fin.val (hv ⟨q, hq⟩).2.1⟩, fun q => (hv q).2.2⟩
  · rintro ⟨hI, hq, hid, hx⟩
    exact ⟨_, hI, _, fun q => ⟨(hid q q.isLt).1, Fin.ext (hid q q.isLt).2, hx q⟩, by rw [← hq]⟩

/-- With the strings of Appendix A, Algorithm 5 succeeds and the private elements are `x_q[i]`. -/
theorem generatePrivateKey_pseudorandom (SEED I) : ∃ sk, generatePrivateKey (pseudorandom (some SEED) (some I)) =
    some sk ∧ sk.I = I ∧ ∀ q i, sk.OTS_PRIV[q].x[i] = x SEED I q i :=
  have := bounds
  ⟨⟨I, .ofFn fun q => ⟨I, ⟨q, by omega⟩, .ofFn (x SEED I q)⟩, 0⟩,
    generatePrivateKey_eq_some.2 ⟨rfl, rfl, by simp [PrivateKey.Identified], by simp [pseudorandom]⟩, rfl, by simp⟩

/-- Signing succeeds if and only if the key is not exhausted and the draw of `C` succeeds. -/
theorem isSome_sign (sk : PrivateKey) (message random hm) :
    (sign sk message random hm).isSome ↔ sk.q.val ≠ 2 ^ h ∧ random.isSome := by
  have := sk.q.isLt
  unfold sign
  cases random <;> by_cases hq : sk.q.val < 2 ^ h <;> simp [hq, LMOTS.sign] <;> omega

/-- A signature names the leaf `q` of the key and holds a one-time signature by `OTS_PRIV[q]`. The next key differs
only in `q`, which is one more, so that no leaf is used twice. -/
theorem sign_state {sk : PrivateKey} {message random hm S next} (hS : sign sk message random hm = some (S, next)) :
    ∃ hq : sk.q.val < 2 ^ h, (strTou32 (first 4 S)).val = sk.q ∧
      LMOTS.sign sk.OTS_PRIV[sk.q.val] message random hm = some (bytes S 4 (7 + n * (p + 1))) ∧
      next.q.val = sk.q + 1 ∧ next.I = sk.I ∧ next.OTS_PRIV = sk.OTS_PRIV := by
  have := bounds
  obtain ⟨hq, ots, hots, e, rfl⟩ := sign_eq_some.1 hS
  refine ⟨hq, ?_, ?_, rfl, rfl, rfl⟩
  · rw [first_eq (v := u32str sk.q (by omega)) (by rw [e]; cut), strTou32_u32str]
  · exact hots.trans (congrArg some (first_eq (by rw [e]; cut)).symm)

omit P O in
/-- The example of 5.4: for `h = 3` and `q = 2`, the path consists of the nodes 11, 4 and 3. -/
theorem example_path : let _ : ParameterSet := ⟨0, Fips180.SHA256.bytes, 32, 3, by decide⟩
    (List.finRange h).map (fun i => (sibling ⟨2, by decide⟩ i).val) = [11, 4, 3] := by
  decide

variable (I : Vector Byte 16) (K : Fin (2 ^ h) → Vector Byte n)

/-- The values of the left siblings of the nodes on the path from `r` to the root. -/
private def stack (r : Nat) (hr : r < 2 ^ (h + 1)) : List (Vector Byte m) :=
  if _ : r ≤ 1 then [] else if r % 2 = 1 then T I K (r - 1) :: stack (r / 2) (by omega) else stack (r / 2) (by omega)

private theorem stack_pow (e : Nat) (hr) : stack I K (2 ^ e) hr = [] := by
  induction e with
  | zero => rw [stack]; rfl
  | succ e ih =>
    have := Nat.two_pow_pos e
    rw [stack, dif_no (by omega), if_no (by omega)]
    simp only [show 2 ^ (e + 1) / 2 = 2 ^ e by omega, ih]

private theorem while_stack (e j r : Nat) (hj : j < 2 ^ e ∧ r = 2 ^ e + j ∧ 2 ^ e ≤ 2 ^ h) (h₁ h₂ h₃) :
    (iterative.while I r j (T I K r h₁) (stack I K r h₂) h₃).map (fun x => x.1 :: x.2) =
      some (if _ : j + 1 < 2 ^ e then stack I K (r + 1) (by omega) else [T I K 1 (by have := bounds; omega)]) := by
  have := bounds
  induction e generalizing j r with
  | zero =>
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ r = 1 := by omega
    rw [iterative.while, stack]; simp
  | succ e ih =>
    rw [iterative.while]
    split
    · have := ih (j / 2) (r / 2) (by omega) (by omega) (by omega) (by omega)
      rw [stack, dif_no (by omega), if_yes (by omega)]
      rw [T_interior I K (by omega)] at this
      simp only [show (r - 1) / 2 = r / 2 by omega, show (j - 1) / 2 = j / 2 by omega,
        show 2 * (r / 2) = r - 1 by omega, show r - 1 + 1 = r by omega] at this ⊢
      rw [this]
      congr 1
      split
      · rw [dif_yes (by omega), stack.eq_1 I K (r + 1), dif_no (by omega), if_no (by omega)]
        congr 1; omega
      · rw [dif_no (by omega)]
    · rw [dif_yes (by omega), stack.eq_1 I K (r + 1), dif_no (by omega), if_yes (by omega), stack,
        dif_no (by omega), if_no (by omega)]
      simp [show (r + 1) / 2 = r / 2 by omega]

private theorem length_stack (e r : Nat) (hr) (he : r < 2 ^ (e + 1)) :
    (stack I K r hr).length ≤ e ∧ (r + 1 = 2 ^ (e + 1) → (stack I K r hr).length = e) := by
  induction e generalizing r with
  | zero => rw [stack, dif_yes (by omega)]; simp
  | succ e ih =>
    have := ih (r / 2) (by omega) (by omega)
    have := Nat.two_pow_pos e
    rw [stack]; grind

/-- One pass of the outer loop of Appendix C. -/
def iterative.pass (stack : List (Vector Byte m)) (i : Fin (2 ^ h)) : Option (List (Vector Byte m)) :=
  have := bounds
  (iterative.while I (2 ^ h + i) i (T I K (2 ^ h + i)) stack (by omega)).map fun (temp, rest) => temp :: rest

theorem iterative.eq_foldlM : iterative I K = ((List.finRange (2 ^ h)).foldlM (pass I K) []).bind List.head? := by
  simp only [iterative, Nat.add_comm _ (2 ^ h), bind_pure_comp]
  rw [List.forIn_yield_eq_foldlM]
  congr; funext st i; simp only [pass, T_leaf]; rfl

private theorem passes (k : Nat) (hk : k ≤ 2 ^ h) : ((List.finRange (2 ^ h)).take k).foldlM (iterative.pass I K) [] =
    some (if _ : k < 2 ^ h then stack I K (2 ^ h + k) (by omega) else [T I K 1 (by have := bounds; omega)]) := by
  have := bounds
  have := foldlM_take (fun k => if _ : k < 2 ^ h then stack I K (2 ^ h + k) (by omega) else [T I K 1])
    (iterative.pass I K) (fun i => by
      simp only [i.isLt, ↓reduceDIte]; exact while_stack I K h i _ ⟨i.isLt, rfl, Nat.le_refl _⟩ ..) k hk
  simpa only [Nat.add_zero, stack_pow, Nat.two_pow_pos, ↓reduceDIte] using this

/-- The algorithm of Appendix C never pops an empty stack, and computes `T[1]`. -/
theorem iterative_eq : iterative I K = some (T I K 1 (by have := bounds; omega)) := by
  have := passes I K _ (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at this
  simp [iterative.eq_foldlM, this]

/-- Before each pass the stack holds at most `h` values, and before the last pass it holds `h`. -/
theorem iterative.depth (k : Fin (2 ^ h)) : ∃ stack, ((List.finRange (2 ^ h)).take k).foldlM (pass I K) [] =
    some stack ∧ stack.length ≤ h ∧ (k.val + 1 = 2 ^ h → stack.length = h) := by
  have := length_stack I K h (2 ^ h + k) (by omega) (by omega)
  exact ⟨_, passes I K k (by omega), by simpa using this.1, fun e => by simpa using this.2 (by omega)⟩

omit P O in
/-- 5: the root has number 1, and the children of node `N` have the numbers `2 * N` and `2 * N + 1`. -/
theorem node_num_tree (i : Nat) (j : Fin (2 ^ i)) : node_num 0 0 = 1 ∧
    node_num (i + 1) ⟨2 * j, by omega⟩ = 2 * node_num i j ∧
    node_num (i + 1) ⟨2 * j + 1, by omega⟩ = 2 * node_num i j + 1 := by
  simp only [node_num]; omega

omit P O in
/-- 5: each node has a number of its own. -/
theorem node_num_inj {i i' j j'} (e : node_num i j = node_num i' j') : i = i' ∧ j.val = j'.val := by
  have level {a b} (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) (e : node_num a x = node_num b y) : a ≤ b :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (show 1 < 2 by omega)).1 (by simp only [node_num] at e; omega))
  obtain rfl := Nat.le_antisymm (level _ _ e) (level _ _ e.symm)
  simp only [node_num] at e; omega

omit P O in
/-- 5.1: the rows of Tables 1 and 2 share their hash function, and parameter sets that do so have `m = n`. -/
theorem recommendedHash : (∀ P ∈ Table2, ∀ Q ∈ LMOTS.Table1, RecommendedHash P Q) ∧
    ∀ P Q, RecommendedHash P Q → P.m = Q.n :=
  ⟨by simp only [Table2, LMOTS.Table1, List.forall_mem_cons]; and_intros <;> first | rfl | nofun,
    fun P Q e => by rw [P.valid.1, Q.valid.1, e]⟩

end LMS
end Standards.Rfc8554
