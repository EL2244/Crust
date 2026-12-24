import PayingToy.ToyCubeHash
/-! The check is sound: the toy function is Good, for any link and key. -/
set_option exponentiation.threshold 2000
set_option linter.deprecated false
namespace PayingToy
open WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame TapeTheorems
theorem val_app : ∀ s t : Str, val (s ++ t) = val s + 256 ^ s.length * val t
  | [], t => by simp [val]
  | b :: s, t => by rw [List.cons_append, val, val, val_app s t, List.length_cons]; ring
theorem val_le : ∀ k n, val (le k n) = n % 256 ^ k
  | 0, n => by simp [le, val, Nat.mod_one]
  | k + 1, n => by rw [le, val, val_le k, pow_succ', Nat.mod_mul]; rfl
theorem take_le : ∀ j k n, (le (j + k) n).take j = le j n
  | 0, _, _ => rfl
  | j + 1, k, n => by rw [Nat.add_right_comm, le, le, List.take_succ_cons, take_le j]
theorem val_zero (n) : val (LoggedLedger.Frame.zero n) = 0 := by rw [← le_zero, val_le, Nat.zero_mod]
theorem key_inj : ∀ {s t : Str}, key s = key t → s = t
  | [], [], _ => rfl
  | [], b :: t, e => by
    have : val (t ++ [1]) ≠ 0 := by rw [val_app]; simp [val]
    simp only [key, List.nil_append, List.cons_append, val, Fin.val_one] at e; omega
  | b :: t, [], e => by
    have : val (t ++ [1]) ≠ 0 := by rw [val_app]; simp [val]
    simp only [key, List.nil_append, List.cons_append, val, Fin.val_one] at e; omega
  | b :: s, c :: t, e => by
    simp only [key, List.cons_append, val] at e
    rw [Fin.ext (a := b) (b := c) (by omega), key_inj (s := s) (t := t) (by unfold key; omega)]
theorem mix_lt (n) : mix n < 2 ^ 255 ∧ mix n % 2 = 0 := by unfold mix; split_ifs <;> omega
theorem force_eq (n k) : force n k = k n := by cases n <;> rfl
theorem strict_eq (k) : ∀ l acc, strict l acc k = k ((l.map fun a => (a, mix a)).reverse ++ acc)
  | [], _ => rfl
  | a :: l, acc => by rw [strict, force_eq, force_eq, strict_eq k l]; simp
theorem apart_ok : ∀ k l, apart k l = true → ∀ a ∈ l, a.2 ≠ 0 ∧ ∀ b ∈ l, a.2 = b.2 → a.1 = b.1
  | 0, l, h => by simpa [apart, or_iff_not_imp_left] using h
  | k + 1, l, h => fun a m => by
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 h
    cases e : a.2.testBit (k + 1)
    · exact (apart_ok k _ y a (List.mem_filter.2 ⟨m, by simp [e]⟩)).imp_right fun z b n u => z b (List.mem_filter.2 ⟨n, by simp [← u, e]⟩) u
    · exact (apart_ok k _ x a (List.mem_filter.2 ⟨m, e⟩)).imp_right fun z b n u => z b (List.mem_filter.2 ⟨n, u ▸ e⟩) u
theorem chk_ok {l g c d} (h : chk l g c d = true) {C : List Cl} (s : ∀ b ∈ C, b ∈ l ∨ key (str b) ∈ fam g (key (str c)) ∨ key (str b) ∈ fam g (key (str d))) :
    ∀ u ∈ C.map str, mix (key u) ≠ 0 ∧ ∀ v ∈ C.map str, mix (key u) = mix (key v) → u = v := by
  rw [chk, force_eq, force_eq, strict_eq] at h
  have k : ∀ u ∈ C.map str, (key u, mix (key u)) ∈ _ := List.forall_mem_map.2 fun b m => List.mem_append_left [] (List.mem_reverse.2
    (List.mem_map_of_mem (f := fun a => (a, mix a)) (List.mem_append.2 ((s b m).imp (List.mem_map_of_mem (f := fun c => key (str c))) List.mem_append.2))))
  exact fun u m => (apart_ok _ _ h _ (k u m)).imp_right fun z v n e => key_inj (z _ (k v n) e)
theorem key_str {t i L} (l : L.flatten.length = 128) (w : i + 2 ^ 51 * t < 2 ^ 56) :
    key (Fr.str fill ⟨t, i, L⟩) = val L.flatten + 2 ^ 1024 * (i + 2 ^ 51 * t + 2 ^ 56) := by
  rw [key, Fr.str, l, show fill 128 = 0 from rfl, List.append_assoc, val_app, val_app (le _ _), val_le, le_len, Nat.mod_eq_of_lt (b := 256 ^ 7) w]
  simp [LoggedLedger.Frame.zero, -List.length_flatten, l, val]
theorem key_nf (k c) {f} (l : f < 1024) : key (str (.nf k c f)) = key (str (.nf k c 0)) + 2 ^ 1024 * f := by
  rw [str, str, Real.fr, Real.fr, key_str (by simp) (by omega), key_str (by simp) (by omega)]; ring
theorem gn_eq (n) : mix n + 2 ^ 1024 * (2 ^ 51 * 12 + 2 ^ 56) = gn n := by unfold gn; rfl
theorem key_nm (s) : key (str (.nm (toyH s))) = gn (key s) := by
  have := mix_lt (key s)
  have e : val (toyH s).1 = mix (key s) := (val_le 64 _).trans (Nat.mod_eq_of_lt (this.1.trans (by norm_num)))
  rw [str, Real.fr, key_str (by simp) (by omega), List.flatten_cons, List.flatten_singleton, val_app, val_zero, e, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  exact gn_eq _
theorem mix_vk (Y) : mix (key (str (.vk Y))) = 0 := by
  have := val_lt [le 8 0, Y.1, LoggedLedger.Frame.zero 72].flatten
  rw [show [le 8 0, Y.1, LoggedLedger.Frame.zero 72].flatten.length = 128 by simp] at this
  rw [str, Real.fr, key_str (by simp) (by omega), mix, if_pos (by omega)]
variable {L : Type} [Field L] (H : Str → Wd 64) (a : Lnk L)
theorem same (y) : wide0 H a y = wide0 H a0 y ∧ short0 H a y = short0 H a0 y ∧ n0 (oc H a y) = n0 (oc H a0 y) ∧ n0 (op H a y) = n0 (op H a0 y) := by
  have k : ∀ (L : Type) [Field L] (a : Lnk L), (par H a).ix (ff H a y).l = 0 ∧ groups (ff H a y).sd.n = 1 :=
    fun _ _ _ => ⟨(by norm_num : (101 - 512) / 2 ^ 15 = 0), (rfl : groups 2 = 1)⟩
  refine ⟨rfl, ?_, rfl, rfl⟩
  rw [short0, short0, tieCalls, tieCalls, (k L a).1, (k L a).2, (k ℚ a0).1, (k ℚ a0).2]
  rfl
theorem cut_eq {s t} (e : (par H a).cut (toyH s) = (par H a).cut (toyH t)) : mix (key s) = mix (key t) :=
  le_inj (k := 62) ((mix_lt _).1.trans (by norm_num)) ((mix_lt _).1.trans (by norm_num))
    ((take_le 62 2 _).symm.trans ((congrArg Subtype.val e).trans (take_le 62 2 _)))
theorem bits_eq {s t} (e : (par H a).bits (toyH s) = (par H a).bits (toyH t)) : mix (key s) = mix (key t) := by
  have k : ∀ s, val ((par H a).c32 (toyH s)).1 = mix (key s) % 256 ^ 32 := fun s => (congrArg val (take_le 32 32 _)).trans (val_le _ _)
  have e := (nmf_iff ((par H a).c32 (toyH s)) ((par H a).c32 (toyH t))).1 e
  have := mix_lt (key s); have := mix_lt (key t)
  rw [k, k] at e; omega
theorem fam_nf (o : (par H a).Opening) (g) {f} (l : f ∈ List.range (2 ^ (par H a).dE)) : g (key (str (.nf o.kx o.cm f))) ∈ fam g (key (str (n0 o))) :=
  have l : f < 1024 := List.mem_range.1 l
  List.mem_map.2 ⟨f, List.mem_range.2 l, by rw [key_nf _ _ l]; rfl⟩
theorem good' (hH : ∀ s, H s = toyH s) (c0 : chk (wide0 H a0 (num 64 0)) id (n0 (oc H a0 (num 64 0))) (n0 (op H a0 (num 64 0))) = true)
    (c1 : chk (short0 H a0 (num 64 0)) gn (n0 (oc H a0 (num 64 0))) (n0 (op H a0 (num 64 0))) = true) : Good H a := by
  have y : yv H a = num 64 0 := (hH _).trans (congrArg (num 64) (mix_vk _))
  obtain ⟨e0, e1, e2, e3⟩ := same H a (num 64 0)
  rw [← e0, ← e2, ← e3, ← y] at c0
  rw [← e1, ← e2, ← e3, ← y] at c1
  have w := chk_ok c0 (C := wide H a (yv H a)) fun b m => by
    simp only [wide, Opening.wide, List.mem_append, List.mem_map] at m
    rcases m with m | (m | ⟨f, l, rfl⟩) | m | ⟨f, l, rfl⟩
    exacts [.inl m, .inl (by simp only [wide0, List.mem_append, m, true_or, or_true]), .inr (.inl (fam_nf _ _ _ id l)),
      .inl (by simp only [wide0, List.mem_append, m, or_true]), .inr (.inr (fam_nf _ _ _ id l))]
  have k : ∀ (o : (par H a).Opening) f, key (str (.nm (o.y f))) = gn (key (str (.nf o.kx o.cm f))) := fun o f =>
    (congrArg (fun y => key (str (.nm y))) (hH _)).trans (key_nm _)
  have s := chk_ok c1 (C := short H a (yv H a)) fun b m => by
    simp only [short, Opening.short, List.mem_append, List.mem_map] at m
    rcases m with m | ⟨f, l, rfl⟩ | ⟨f, l, rfl⟩
    · exact .inl m
    · rw [k]; exact .inr (.inl (fam_nf _ _ _ gn l))
    · rw [k]; exact .inr (.inr (fam_nf _ _ _ gn l))
  refine ⟨fun u m v n e => ?_, fun u m v n e => ?_⟩ <;> simp only [hH] at e
  · have e := cut_eq H a e
    rcases List.mem_cons.1 m with rfl | m <;> rcases List.mem_cons.1 n with rfl | n
    exacts [rfl, absurd (e.symm.trans (mix_vk _)) (w v n).1, absurd (e.trans (mix_vk _)) (w u m).1, (w u m).2 v n e]
  · exact (s u m).2 v n (bits_eq H a e)
theorem good : Good toyH a := good' _ a (fun _ => rfl) c0 c1
end PayingToy
