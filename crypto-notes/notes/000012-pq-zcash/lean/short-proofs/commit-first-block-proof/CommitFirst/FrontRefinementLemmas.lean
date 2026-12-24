import CommitFirst.RoundSoundnessFollow
import CommitFirst.CheckerFront
import CommitFirst.SymbolicFront
/-! The executable front follows the tree of the soundness proof. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F)
open SampledLists SampledLists.Pt SampledLists.MaskedFront SampledLists.FlatSoundness Finset CompiledCircuits LayoutChecks
theorem pw_eq (a : F) : pw a = (a ^ ·) := funext fun n => by
  induction n with
  | zero => exact (pow_zero a).symm
  | succ n ih => rw [pow_succ, ← ih]; rfl
theorem mem_tab (n) (f : ℕ → F) : mem (tab n f) f = f := funext fun i => by
  unfold mem; split; exacts [tab_get _ (by rwa [← tab_size n f]), rfl]
theorem gt_eq (a : A) (i) : gt a i = if i < a.size then a[i]! else 0 := by
  unfold gt; split <;> simp [*]
theorem hth : th ^ 64 = th ^ 4 + th ^ 3 + th + 1 := by
  have : pw th 64 = pw th 4 + pw th 3 + th + 1 := by decide +kernel
  simpa only [pw_eq] using this
theorem ioF_eq : ioF = TowerField.io th := funext fun a => by
  unfold ioF; split
  · subst a; exact (TowerField.io_zero _).symm
  rw [iom, map_eq, THa, tab_size]
  refine sum_congr rfl fun c m => ?_
  rw [TerminalVerifier.F.bit_eq, if_pos (mem_range.1 m), tab_get _ (mem_range.1 m), pw_eq]
theorem ind : LinearIndependent (ZMod 2) fun z : Fin 64 => (TerminalVerifier.F.pow2 z : F) := Fintype.linearIndependent_iff.2 fun g h j => by
  let f : F →+ ZMod 2 := .mk' (fun a => tE (a.bit j)) fun a b => by rw [TerminalVerifier.F.bit_add, tE_xor rfl]
  have := congrArg f h
  rw [map_sum, map_zero, sum_eq_single j] at this
  · rw [← this]; obtain y | y := (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) (g j) <;> rw [y]
    · simp
    · simp [f, TerminalVerifier.F.bit_pow2 j (by omega) j (by omega), tE]
  · intro i _ n; obtain y | y := (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) (g i) <;> rw [y]
    · simp
    · simp [f, TerminalVerifier.F.bit_pow2 i (by omega) j (by omega), tE, Fin.val_inj, n]
  · simp
noncomputable def ax (l hc : ℕ) : Ax F l hc := axV l hc TerminalVerifier.F.pow2 ind th hth
theorem lo_ten {k} (w : F → Bool → F) (x : Fin k → F) (u v : ℕ → F) (h : ∀ b : Fin k, w (x b) false = u b ∧ w (x b) true = v b) :
    atN (nLo k) (MaskedFront.ten w x) = gt (ten u v k) := funext fun i => by
  rw [at_lo, gt_eq, (ten_ok u v k).1]
  split_ifs with c; swap; · rfl
  rw [(ten_ok u v k).2 i c, Finset.prod_range]
  exact prod_congr rfl fun b _ => by cases i.testBit b; exacts [(h b).1, (h b).2]
theorem hi_ten {k} (w : F → Bool → F) (x : Fin k → F) (u v : ℕ → F) (h : ∀ b : Fin k, w (x b) false = u b.rev ∧ w (x b) true = v b.rev) :
    atN (nHi k) (MaskedFront.ten w x) = gt (ten u v k) := funext fun i => by
  rw [← lo_ten w (fun b => x b.rev) u v fun b => by simpa using h b.rev, at_lo, at_hi, ← Equiv.prod_comp Fin.revPerm]
  simp
variable {t : Tx} {r k : ℕ} {x : Fin k → F} (h : ∀ b, x b = t.c (r + b) 0)
include h
theorem hx_eq : atN (nHi k) (MaskedFront.ten tw x) = gt (t.hx r k) :=
  hi_ten _ _ _ _ fun b => ⟨rfl, (h b).trans (congrArg (t.c · 0) (by have := b.2; rw [Fin.val_rev]; omega))⟩
theorem hy_eq : atN (nHi k) (MaskedFront.ten twi x) = gt (t.hy r k) :=
  hi_ten _ _ _ _ fun b => ⟨rfl, congrArg (·⁻¹) ((h b).trans (congrArg (t.c · 0) (by have := b.2; rw [Fin.val_rev]; omega)))⟩
theorem nz_ok (z : t.nz r k = true) (b) : x b ≠ 0 := by
  rw [h]; simp only [Tx.nz, Nat.all_eq_finRange_all, List.all_eq_true] at z; simpa using z b (List.mem_finRange b)
omit h
theorem gt_N (N : Nu k) {f : Cube k → F} {a : A} (h : atN N f = gt a) (c) : f c = a[(N c).1]! := by
  rw [← atN_N N f, h]; simp [gt, getElem!_def]; cases a[(N c).1]? <;> rfl
theorem atP_tab {B : DB} {hc} (a : Ax F B.d.NI hc) {f} {g : ℕ → F} (h : ∀ u i, f u i = g (a.pos u i)) : a.atP f = gt (tab 12288 g) := funext fun p => by
  rw [gt_eq, tab_size, Ax.atP]
  split_ifs with c d d
  · rw [atN, dif_pos (by omega), h, tab_get _ d, Ax.pos]; simp [Nat.div_add_mod]
  all_goals first | omega | rfl
variable {ε : ℚ}
theorem Fol.draws {e} : ∀ n (l : List Rs) i, l.length = n → (∀ r ∈ l, e ≤ ε * 2 ^ r.g) →
    Fol ε l i (draws F e 8 n) fun τ c => ∀ a j, c a j = τ.1.c (i + a) j
  | 0, [], _, _, _ => .ret fun _ a => a.elim0
  | n + 1, r :: l, i, h, g => .round (fun _ _ => ()) (fun x j => x (j.castAdd _)) (.res (Fin.castAdd_injective _ _)) (g r (by simp)) fun m nm x => by
    rw [← List.append_nil l]
    refine (Fol.draws n l (i + 1) (by simpa using h) fun r k => g r (by simp [k])).bind fun o => .ret fun τ a b => ?_
    rw [Fin.forall_fin_succ]
    exact ⟨fun j => (b.c j (by omega)).symm, fun c j => (a c j).trans (by rw [Fin.val_succ, Nat.add_right_comm, Nat.add_assoc])⟩
def el (m : Ln) (i : ℕ) : F := ⟨m[2 * i]!, m[2 * i + 1]!⟩
theorem Fol.hr {r : Rs} (he : 2 / (Fintype.card F : ℚ) ≤ ε * 2 ^ r.g) (n i v) : Fol ε (.replicate n r) i (Hr F n v)
    fun τ o => (∀ b, o.1 b = τ.1.c (i + b) 0) ∧ o.2 = v + τ.1.hv i n :=
  (Fol.iter he (fun m => (el m 0, el m 1)) n i _ (fun _ x m => x⁻¹ * m.1 + x * m.2) v fun _ _ _ _ => by rw [one_mul]).mono
    fun τ o a => ⟨a.1, by rw [a.2, Tx.hv, sum_eq, Finset.sum_range]; rfl⟩
theorem Fol.er {r : Rs} (he : 2 / (Fintype.card F : ℚ) ≤ ε * 2 ^ r.g) {n} (i) (p : Fin n → F) (v) : Fol ε (.replicate n r) i (Er p v)
    fun τ o => (∀ b, o.1 b = τ.1.c (i + b) 0) ∧ o.2 = v + ∑ b : Fin n, ((τ.1.c (i + b) 0 + p b) * τ.1.m (i + b) 0 +
      (τ.1.c (i + b) 0 * τ.1.c (i + b) 0 + p b) * τ.1.m (i + b) 1) :=
  (Fol.iter he (fun m (j : Fin 2) => el m j) n i _ (fun b x m => wP (fun _ => p b) x m) v fun _ _ _ _ => rfl).mono
    fun τ o a => ⟨a.1, by simp only [a.2, wP_two, CharTwo.sub_eq_add, sq]; rfl⟩
/-- a label a/2^128 under gb a ground bits -/
theorem gb_ok (s : Sh) (h : 3 ≤ s.gg) (a : ℕ) : (a : ℚ) / Fintype.card F ≤ 1 / 2 ^ (125 + s.gg) * 2 ^ s.gb a := by
  have : (a : ℚ) ≤ 2 ^ clog a := by
    unfold clog; norm_cast; split
    · simpa
    · have := Nat.lt_log2_self (n := a - 1); omega
  rw [cardF, Sh.gb, show 125 + s.gg = 128 + (s.gg - 3) by omega, pow_add, pow_add]
  rw [Nat.cast_pow, Nat.cast_ofNat]; field_simp; exact this

end CommitFirst.ByteVerifier
