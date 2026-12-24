import PaidCells.HashCheckWide
import PaidCells.HashCheckShort
/-! The checks are sound: the toy sponge is Good for the key whose image is zero. -/
set_option exponentiation.threshold 2000
set_option linter.deprecated false
namespace PaidCells
open WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame TapeTheorems PayingToy LoggedLedger.NarrowNodeRig.Mixed
theorem strict_eq (v k) : ∀ l acc, strict v l acc k = k ((l.map fun a => (a, v a)).reverse ++ acc)
  | [], _ => rfl
  | a :: l, acc => by rw [strict, force_eq, force_eq, strict_eq v k l]; simp
theorem chk_ok {v l g c d} (h : chk v l g c d = true) {C : List Cl} (s : ∀ b ∈ C, b ∈ l ∨ key (str b) ∈ fam g (key (str c)) ∨ key (str b) ∈ fam g (key (str d))) :
    ∀ u ∈ C.map str, ∀ w ∈ C.map str, v (key u) = v (key w) → u = w := by
  rw [chk, force_eq, force_eq, strict_eq] at h
  have k : ∀ u ∈ C.map str, (key u, v (key u)) ∈ _ := List.forall_mem_map.2 fun b m => List.mem_append_left [] (List.mem_reverse.2
    (List.mem_map_of_mem (f := fun a => (a, v a)) (List.mem_append.2 ((s b m).imp (List.mem_map_of_mem (f := fun c => key (str c))) List.mem_append.2))))
  exact fun u m w n e => key_inj ((apart_ok _ _ h _ (k u m)).2 _ (k w n) e)
theorem val_sp (c : Cl) : val (spH (str c)).1 = mix (key (str c)) := by
  have l : (str c).length % 136 = 135 := by simp only [str, Fr.str, List.length_append, zero_len, le_len, fill]; omega
  generalize str c = s at l
  have lt := val_lt s
  have k : key s = val s + 2 ^ (8 * s.length) := by rw [PayingToy.key, val_app, pow_mul]; simp [val]
  have g : (key s).log2 = 8 * s.length := by
    rw [show 256 = 2 ^ 8 from rfl, ← pow_mul] at lt
    rw [Nat.log2_eq_log_two, k]
    exact Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_left _ _) (by rw [pow_succ]; omega)
  rw [mix_eq, mix0, g, k, spH, hN, num, val_le, Fast.padB, if_pos l, val_app, show 8 * s.length / 1088 = s.length / 136 by omega, pow_mul,
    show val [(31 : Byte) + 128] = 159 from rfl, show 256 ^ 64 = 2 ^ 512 by norm_num]
  congr 2
  rw [show 2 ^ 8 = 256 from rfl]; ring
theorem val_take (j k) (w : Wd (j + k)) : val (w.1.take j) = val w.1 % 256 ^ j := by
  have := le_val w.1
  rw [w.2] at this
  rw [← this, take_le, val_le, val_le, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_add_right _ _))]
variable {L : Type} [Field L] (a : Lnk L)
theorem gn_eq (n) : mix n + 2 ^ 1024 * (2 ^ 51 * 12 + 2 ^ 56) = gn n := by unfold gn; rfl
theorem key_nm' (x : Wd 64) : key (str (.nm x)) = val x.1 + 2 ^ 1024 * (2 ^ 51 * 12 + 2 ^ 56) := by
  rw [str, Real.fr, key_str (by simp) (by omega), List.flatten_cons, List.flatten_singleton, val_app, val_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
theorem good' {H : Str → Wd 64} (hv : ∀ c, val (H (str c)).1 = mix (key (str c))) (z : a.Fk a.z = num 48 0) {y0} (y : yv H a = y0)
    (c0 : chk vw (.vk (num 48 0) :: wide0 H a0 y0) id (n0 (oc H a0 y0)) (n0 (op H a0 y0)) = true)
    (c1 : chk vs (short0 H a0 y0) gn (n0 (oc H a0 y0)) (n0 (op H a0 y0)) = true) : Good H a := by
  obtain ⟨e0, e1, e2, e3⟩ := same H a y0
  rw [← e0, ← e2, ← e3, ← y, ← z] at c0
  rw [← e1, ← e2, ← e3, ← y] at c1
  have w := chk_ok c0 (C := .vk (a.Fk a.z) :: wide H a (yv H a)) fun b m => by
    simp only [wide, Opening.wide, List.mem_append, List.mem_map, List.mem_cons (a := b) (b := .vk _)] at m
    rcases m with m | m | (m | ⟨f, l, rfl⟩) | m | ⟨f, l, rfl⟩
    exacts [.inl (m ▸ .head _), .inl (.tail _ m), .inl (List.mem_cons_of_mem _ (by simp only [wide0, List.mem_append, m, true_or, or_true])), .inr (.inl (fam_nf _ _ _ id l)),
      .inl (List.mem_cons_of_mem _ (by simp only [wide0, List.mem_append, m, or_true])), .inr (.inr (fam_nf _ _ _ id l))]
  have k : ∀ (o : (par H a).Opening) f, key (str (.nm (o.y f))) = gn (key (str (.nf o.kx o.cm f))) := fun o f =>
    (key_nm' _).trans ((congrArg (· + _) (hv _)).trans (gn_eq _))
  have s := chk_ok c1 (C := short H a (yv H a)) fun b m => by
    simp only [short, Opening.short, List.mem_append, List.mem_map] at m
    rcases m with m | ⟨f, l, rfl⟩ | ⟨f, l, rfl⟩
    · exact .inl m
    · rw [k]; exact .inr (.inl (fam_nf _ _ _ gn l))
    · rw [k]; exact .inr (.inr (fam_nf _ _ _ gn l))
  refine ⟨fun u m v n e => w u m v n ?_, fun u m v n e => s u m v n ?_⟩ <;> obtain ⟨b, -, rfl⟩ := List.mem_map.1 m <;> obtain ⟨c, -, rfl⟩ := List.mem_map.1 n
  · have e := congrArg (fun x : Wd 62 => val x.1) e
    have t := fun c => val_take 62 2 (H (str c))
    simp only [hv, show 256 ^ 62 = 2 ^ 496 by norm_num] at t
    unfold vw
    rw [← t, ← t]; exact congrArg sc e
  · have e := (nmf_iff ((par H a).c32 (H (str b))) ((par H a).c32 (H (str c)))).1 e
    have t := fun c => val_take 32 32 (H (str c))
    simp only [hv, show 256 ^ 32 = 2 ^ 256 by norm_num] at t
    unfold vs
    rw [← t, ← t]; exact congrArg sc e
theorem sp_good (z : a.Fk a.z = num 48 0) : Good spH a := good' a val_sp z (by rw [yv, z, y0]) c0 c1
end PaidCells
#print axioms PaidCells.sp_good
