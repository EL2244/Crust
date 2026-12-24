import Vrf.Hash.ChainTree.Proof.Unique
/-! Bytes of points and proofs, and the numbers. -/
noncomputable section
namespace Vrf.Hash
open Classical Common Quantum Vrf.Core
@[simp] theorem be_length (n a : ℕ) : (be n a).length = n := by simp [be]
theorem be_succ (n a : ℕ) : be (n + 1) a = Fin.ofNat 256 (a / 256 ^ n) :: be n a := by simp [be, List.range_succ]
theorem be_mod {n a b : ℕ} (h : be n a = be n b) : a % 256 ^ n = b % 256 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [be_succ, be_succ, List.cons.injEq, Fin.ext_iff] at h
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih h.2]
    exact congrArg _ (congrArg _ h.1)
theorem be_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : be n a = be n b) : a = b := by
  have := be_mod h; rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem be_ix {c c' : Fin (2 ^ 32)} (h : be 4 c = be 4 c') : c = c' := Fin.ext (be_inj c.2 c'.2 h)
theorem prefix_app {α : Type} {a a' b b' : List α} (h : a.length = a'.length) : a ++ b <+: a' ++ b' ↔ a = a' ∧ b <+: b' := by
  refine ⟨fun ⟨t, e⟩ => ?_, fun ⟨e, h⟩ => e ▸ (List.prefix_append_right_inj _).2 h⟩
  rw [List.append_assoc] at e
  exact ⟨(List.append_inj e h).1, t, (List.append_inj e h).2⟩
theorem prefix_eq {α : Type} {a a' : List α} (h : a.length = a'.length) : a <+: a' ↔ a = a' :=
  ⟨fun p => p.eq_of_length h, fun e => e ▸ List.prefix_rfl⟩
/-- An input that begins another has the same fields, up to the message. -/
theorem bytes_prefix {a b : ℕ} {x y : Point (Str a) (Str b) Bytes} (h : x.bytes <+: y.bytes) : x = y ∨
    ∃ pk c j v m m', x = .output pk c j v m ∧ y = .output pk c j v m' ∧ be 8 m.length = be 8 m'.length ∧ m <+: m' := by
  cases x <;> cases y <;> simp only [Point.bytes, List.append_assoc] at h <;> rw [prefix_app (by simp)] at h <;>
    first
    | exact absurd h.1 (by decide)
    | ((try simp (disch := simp) only [prefix_app] at h); (simp (disch := simp) only [prefix_eq, List.ofFn_inj] at h))
  · exact .inl (by rw [h.2])
  · exact .inl (by rw [h.2.1, be_ix h.2.2])
  · exact .inl (by rw [h.2])
  · exact .inl (by rw [h.2.1, be_ix h.2.2.1, h.2.2.2])
  · exact .inl (by rw [h.2.1, h.2.2])
  · obtain ⟨-, rfl, hc, hj, rfl, hl, hm⟩ := h
    cases be_ix hc; cases be_ix hj
    exact .inr ⟨_, _, _, _, _, _, rfl, rfl, hl, hm⟩
theorem separated : Separated := fun a b x y => by
  refine ⟨fun h => ?_, fun l h => ?_⟩
  · rcases bytes_prefix (h ▸ List.prefix_rfl : x.bytes <+: y.bytes) with e | ⟨pk, c, j, v, m, m', rfl, rfl, -, hm⟩
    · exact e
    · rw [hm.eq_of_length (by simpa [Point.bytes] using congrArg List.length h)]
  · rcases bytes_prefix h with e | ⟨pk, c, j, v, m, m', rfl, rfl, hl, hm⟩
    · exact e
    · rw [hm.eq_of_length (be_inj (l (.output pk c j v m) (by simp) _ _ _ _ _ rfl) (l (.output pk c j v m') (by simp) _ _ _ _ _ rfl) hl)]
theorem wire_length {a b : ℕ} (π : Str a × List (Str b)) : (wire π).length = a + b * π.2.length := by
  simp [wire, List.length_flatMap, mul_comm]
theorem flat_inj {b : ℕ} {l l' : List (Str b)} (h : l.length = l'.length)
    (e : l.flatMap List.ofFn = l'.flatMap List.ofFn) : l = l' := by
  induction l generalizing l' with
  | nil => exact (List.length_eq_zero_iff.1 h.symm).symm
  | cons x l ih =>
    cases l' with
    | nil => simp at h
    | cons y l' =>
      obtain ⟨e₁, e₂⟩ := List.append_inj (show List.ofFn x ++ _ = List.ofFn y ++ _ from e) (by simp)
      rw [List.ofFn_inj.1 e₁, ih (by simpa using h) e₂]
theorem sizes : Sizes := by
  refine ⟨fun a b π π' => ⟨wire_length π, fun h e => ?_⟩, fun Msg g pk c m π h => ?_, fun r hr => ?_⟩
  · obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp)
    exact Prod.ext (List.ofFn_inj.1 e₁) (flat_inj h e₂)
  · rw [wire_length, ((Table.opens_iff ..).1 (Table.opens_of _ h)).1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨_, _, by decide, by decide⟩, rfl, by simp, fun Msg g pk p m π h => by
      rw [wire_length, ((ChainTree.opens_iff ..).1 (ChainTree.opens_of _ h)).1]; rfl⟩
theorem cubic_le {q d : ℝ} (c : ℝ) (hd : 0 ≤ d) (h : d ≤ q) (hc : 0 ≤ c) : cubic q d c ≤ 8 * (q + c) ^ 3 / 2 ^ 256 := by
  refine div_le_div_of_nonneg_right ((min_le_left ..).trans ?_) (by positivity)
  have hq := hd.trans h
  have s : √(2 * d * q) ≤ √2 * q := by
    rw [← Real.sqrt_sq hq, ← Real.sqrt_mul (by norm_num), Real.sqrt_sq hq]; exact Real.sqrt_le_sqrt (by nlinarith)
  have t : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have u : (2 * √(2 * d * q) + c) ^ 2 ≤ (2 * √2 * (q + c)) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at u
  nlinarith [mul_le_mul_of_nonneg_right u (add_nonneg hq hc)]
theorem belowSearch : BelowSearch := fun q d c h => by
  have h1 := cubic_le (q := q) (d := d) c (by positivity) (by exact_mod_cast h) (by positivity)
  refine ⟨h1, div_le_div_of_nonneg_right ((min_le_right ..).trans (Hybrid.main.2.1 0 d c le_rfl (by positivity)).1.le)
    (by positivity), fun hN => ⟨?_, h1.trans ?_⟩⟩ <;> have : (0 : ℝ) ≤ q + c := by positivity
  · rw [birthday, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left hN (sq_nonneg (q + c : ℝ))]
end Vrf.Hash
