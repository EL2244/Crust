import TriangleKeys.Cost.Attribute
import TriangleKeys.Cost.Known
import TriangleKeys.Cost.Sizes

/-!
# Local maps: pairs, numbers and conditions

The lemmas marked `@[locality]` are the rules of the tactic of that name.
-/

namespace TriangleKeys
open Finset

variable {X Y Z : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] [∀ n, Written (Z n)] {a b c : ℝ} {N : ℕ → ℕ}
  {f f' : ∀ n, X n → Y n} {g : ∀ n, X n → Z n} {u v : ∀ n, X n → ℕ} {p q : ∀ n, X n → Prop}

/-! ## Composition -/

theorem Local.congr (h : Local b f) (eq : ∀ n x, f' n x = f n x) : Local b f' := (funext₂ eq : f' = f) ▸ h
theorem LocalNat.congr (h : LocalNat b u) (eq : ∀ n x, v n x = u n x) : LocalNat b v := (funext₂ eq : v = u) ▸ h
theorem Local.of_iff (h : Local b p) (iff : ∀ n x, q n x ↔ p n x) : Local b q := h.congr fun n x => propext (iff n x)

/-- Passing to an object that is written in the same way. -/
theorem Local.of_write (h : Local b f) (eq : ∀ n x, write (g n x) = write (f n x)) : Local b g :=
  ⟨h.known.congr fun n x _ => by rw [bit, eq, bit]⟩

/-- A formula need not be right beyond the end of the result. -/
theorem Local.of_known [hY : Sized Y a] {u : ∀ n, X n → ℕ → ℕ} (h : Known b u)
    (eq : ∀ n x, ∀ k < length (Y n), (bit (f n x) k).val = u n x k) : Local b f :=
  ⟨(Known.ite_lt .arg (.param hY.param) h (.const 0)).congr fun n x k => by
    split_ifs with lt
    exacts [eq n x k lt, by rw [bit_of_le _ (not_lt.1 lt), ZMod.val_zero]]⟩

protected theorem Local.id : Local b fun n (x : X n) => x := ⟨.input⟩

theorem Local.comp {g : ∀ n, Y n → Z n} (hg : Local 0 g) (hf : Local b f) : Local b fun n x => g n (f n x) :=
  ⟨.of_nonneg fun hb => zero_add b ▸ hg.known.comp hf le_rfl hb⟩

theorem LocalNat.comp {g : ∀ n, Y n → ℕ} (hg : LocalNat 0 g) (hf : Local b f) : LocalNat b fun n x => g n (f n x) :=
  ⟨.of_nonneg fun hb => zero_add b ▸ hg.known.comp hf le_rfl hb⟩

theorem Local.call {g : ∀ n, Y n → Z n} (hg : Local b g) (hf : Local 0 f) : Local b fun n x => g n (f n x) :=
  ⟨.of_nonneg fun hb => add_zero b ▸ hg.known.comp hf hb le_rfl⟩

theorem LocalNat.call {g : ∀ n, Y n → ℕ} (hg : LocalNat b g) (hf : Local 0 f) : LocalNat b fun n x => g n (f n x) :=
  ⟨.of_nonneg fun hb => add_zero b ▸ hg.known.comp hf hb le_rfl⟩

/-! ## Pairs -/

@[locality] theorem Local.pair [hY : Sized Y a] (hf : Local b f) (hg : Local b g) : Local b fun n x => (f n x, g n x) :=
  ⟨(Known.ite_lt .arg (.param hY.param) hf.known (hg.known.call (.op .sub .arg (.param hY.param)))).congr fun _ _ _ => by
    rw [bit_pair, apply_ite ZMod.val]⟩

@[locality] theorem Local.fst [Sized Y a] {f : ∀ n, X n → Y n × Z n} (h : Local b f) : Local b fun n x => (f n x).1 :=
  .of_known h.known fun n x k lt => by rw [bit_pair (f n x).1 (f n x).2, ite_eq_left lt]

@[locality] theorem Local.snd [hY : Sized Y a] {f : ∀ n, X n → Y n × Z n} (h : Local b f) : Local b fun n x => (f n x).2 :=
  ⟨(h.known.call (.op .add .arg (.param hY.param))).congr fun n x k => by simp [bit_pair (f n x).1 (f n x).2]⟩

/-! ## Numbers -/

namespace LocalNat

theorem param [h : Param N a] : LocalNat b fun n (_ : X n) => N n := ⟨.param h⟩

theorem const (c : ℕ) : LocalNat b fun n (_ : X n) => c := ⟨.const c⟩

section
variable (hu : LocalNat b u) (hv : LocalNat b v)
include hu hv

@[locality] theorem add : LocalNat b fun n x => u n x + v n x := ⟨.op .add hu.known hv.known⟩
@[locality] theorem sub : LocalNat b fun n x => u n x - v n x := ⟨.op .sub hu.known hv.known⟩
@[locality] theorem mul : LocalNat b fun n x => u n x * v n x := ⟨.op .mul hu.known hv.known⟩
@[locality] theorem div : LocalNat b fun n x => u n x / v n x := ⟨.op .div hu.known hv.known⟩
@[locality] theorem mod : LocalNat b fun n x => u n x % v n x := ⟨.op .mod hu.known hv.known⟩

end

protected theorem bit (hf : Local b f) (hu : LocalNat b u) : LocalNat b fun n x => (bit (f n x) (u n x)).val :=
  ⟨hf.known.call hu.known⟩

/-- An object of `O(log n)` bits can be read as a number. -/
protected theorem number (short : Width (fun n => length (Y n)) a) (hf : Local b f) :
    LocalNat b fun n x => number (f n x) := ⟨.of_nonneg fun hb => by
  have top : Known (b - 0) fun n (_ : X n) _ => 2 ^ length (Y n) := .param short.count
  refine (Known.sum short.param hb (.op .mul ((sub_zero b).symm ▸ hf.known) (.op .div top (.op .shift top .arg)))).congr
    fun n x _ => (number_eq_sum _).trans (sum_congr rfl fun k hk => ?_)
  rw [Nat.div_div_self (pow_dvd_pow 2 (mem_range.1 hk).le) (Nat.two_pow_pos _).ne']⟩

@[locality] theorem finVal [Param N a] {i : ∀ n, X n → Fin (N n)} (h : Local b i) : LocalNat b fun n x => (i n x).val :=
  (LocalNat.number (Y := fun n => Fin (N n)) .clog h).congr (by simp)

@[locality] theorem bitVal {f : ∀ n, X n → F2} (h : Local b f) : LocalNat b fun n x => (f n x).val := .bit h (const 0)

theorem sum_fin [Sized X a] (terms : Param N c) {v : ∀ n, X n → Fin (N n) → ℕ} (le : c ≤ b)
    (h : LocalNat (b - c) fun n (p : X n × Fin (N n)) => v n p.1 p.2) : LocalNat b fun n x => ∑ i, v n x i := by
  obtain ⟨w, hw, spec⟩ := h.known.bind_fin (sub_nonneg.2 le)
  exact ⟨(Known.sum terms le hw).congr fun n x _ => by simp only [sum_range, spec]⟩

end LocalNat

namespace Local

theorem of_number (h : LocalNat b fun n x => number (f n x)) : Local b f :=
  ⟨(Known.op .mod (.op .shift h.known .arg) (.const 2)).congr fun _ _ _ => by rw [bit_eq_digit, ZMod.val_natCast]⟩

/-- It suffices to compute one bit, given its position. -/
theorem of_bits [Sized X a] [Sized Y c]
    (h : LocalNat b fun n (p : X n × Fin (length (Y n))) => (bit (f n p.1) p.2).val) : Local b f := ⟨.of_nonneg fun hb => by
  obtain ⟨w, hw, spec⟩ := h.known.bind_fin hb
  exact (of_known hw fun n x k lt => (spec n x ⟨k, lt⟩).symm).known⟩

theorem const {A : Type} [Written A] (y : A) : Local b fun n (_ : X n) => y := of_number (.const _)

@[locality] theorem finMk {lt : ∀ n x, u n x < N n} (h : LocalNat b u) : Local b fun n x => (⟨u n x, lt n x⟩ : Fin (N n)) :=
  of_number (h.congr (by simp))

@[locality] theorem finOfNat [∀ n, NeZero (N n)] [Param N a] (h : LocalNat b u) : Local b fun n x => Fin.ofNat (N n) (u n x) :=
  finMk (h.mod .param)

@[locality] theorem natCast (h : LocalNat b u) : Local b fun n x => (u n x : F2) :=
  of_number ((h.mod (.const 2)).congr fun _ _ => by simp [number, words, write, ZMod.val_natCast])

/-! ## Conditions -/

private theorem number_prop (p : Prop) [Decidable p] : number p = if p then 1 else 0 := by
  by_cases h : p <;> simp [number, words, write, h, ZMod.val_one]

theorem of_pos (h : LocalNat b u) (iff : ∀ n x, p n x ↔ 0 < u n x) : Local b p := by
  classical
  exact of_number ⟨(Known.ite_lt (.const 0) h.known (.const 1) (.const 0)).congr fun n x _ => by simp only [number_prop, iff]⟩

theorem indicator [∀ n x, Decidable (p n x)] (h : Local b p) : LocalNat b fun n x => if p n x then 1 else 0 :=
  (LocalNat.number (.const _) h).congr fun _ _ => (number_prop _).symm

@[locality] theorem lt (hu : LocalNat b u) (hv : LocalNat b v) : Local b fun n x => u n x < v n x :=
  of_pos (hv.sub hu) fun _ _ => Nat.sub_pos_iff_lt.symm

@[locality] theorem le (hu : LocalNat b u) (hv : LocalNat b v) : Local b fun n x => u n x ≤ v n x :=
  (lt hu (hv.add (.const 1))).of_iff fun _ _ => Nat.lt_succ_iff.symm

@[locality] theorem imp (hp : Local b p) (hq : Local b q) : Local b fun n x => p n x → q n x := by
  classical
  exact (le hp.indicator hq.indicator).of_iff fun _ _ => by split_ifs <;> simp [*]

@[locality] protected theorem not (h : Local b p) : Local b fun n x => ¬p n x := h.imp (const False)

@[locality] protected theorem or (hp : Local b p) (hq : Local b q) : Local b fun n x => p n x ∨ q n x :=
  (hp.not.imp hq).of_iff fun _ _ => or_iff_not_imp_left

@[locality] protected theorem and (hp : Local b p) (hq : Local b q) : Local b fun n x => p n x ∧ q n x :=
  (hp.imp hq.not).not.of_iff (by simp)

@[locality] theorem eq_nat (hu : LocalNat b u) (hv : LocalNat b v) : Local b fun n x => u n x = v n x :=
  ((le hu hv).and (le hv hu)).of_iff fun _ _ => le_antisymm_iff

end Local

theorem Known.ite [∀ n x, Decidable (p n x)] {u v : ∀ n, X n → ℕ → ℕ} (h : Local b p) (hu : Known b u) (hv : Known b v) :
    Known b fun n x k => if p n x then u n x k else v n x k :=
  (ite_lt (const 0) h.indicator.known hu hv).congr fun n x _ => by by_cases holds : p n x <;> simp [holds]

@[locality] protected theorem LocalNat.ite {_ : ∀ n x, Decidable (p n x)} (h : Local b p) (hu : LocalNat b u)
    (hv : LocalNat b v) : LocalNat b fun n x => if p n x then u n x else v n x :=
  ⟨.ite h hu.known hv.known⟩

@[locality] protected theorem Local.ite {_ : ∀ n x, Decidable (p n x)} (h : Local b p) (hf : Local b f) (hf' : Local b f') :
    Local b fun n x => if p n x then f n x else f' n x :=
  ⟨(Known.ite h hf.known hf'.known).congr fun _ _ _ => by split_ifs <;> rfl⟩

/-! ## Optional values -/

namespace Local
variable {o : ∀ n, X n → Option (Z n)}

private theorem bit_none (A : Type) [Written A] (k : ℕ) : bit (none : Option A) k = 0 := by
  simp only [bit, write, Option.elim, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

@[locality] protected theorem none : Local b fun n (_ : X n) => (none : Option (Y n)) :=
  ⟨(Known.const 0).congr fun _ _ _ => by rw [bit_none, ZMod.val_zero]⟩

@[locality] protected theorem some (h : Local b f) : Local b fun n x => some (f n x) :=
  ((const (1 : F2)).pair h).of_write fun _ _ => rfl

@[locality] theorem optionElim [Sized X a] {g : ∀ n, X n → Z n → Y n} (ho : Local 0 o) (hf : Local b f)
    (hg : Local b fun n (p : X n × Z n) => g n p.1 p.2) : Local b fun n x => (o n x).elim (f n x) (g n x) :=
  ⟨.of_nonneg fun hb => by
    obtain ⟨w, hw, spec⟩ := hg.known.bind (ho.known.call (.op .add (.op .unpair_snd .arg .arg) (.const 1))) hb
    refine (Known.ite_lt (.const 0) ((ho.known.mono le_rfl hb).call (.const 0)) (hw.call (.op .pair .arg .arg)) hf.known).congr
      fun n x k => ?_
    cases present : o n x with
    | none => simp [bit_none]
    | some z => exact ((ite_eq_left Nat.one_pos).trans (spec n x k z (fun t => by rw [present, Nat.unpair_pair]; rfl) k)).symm⟩

/-! ## Bits, and other objects that are added bit by bit -/

@[locality] theorem zero [∀ n, AddCommMonoid (Y n)] [∀ n, Linear (Y n)] : Local b fun n (_ : X n) => (0 : Y n) :=
  ⟨(Known.const 0).congr fun _ _ _ => by rw [bit_zero, ZMod.val_zero]⟩

@[locality] theorem add [∀ n, AddCommMonoid (Y n)] [∀ n, Linear (Y n)] (hf : Local b f) (hf' : Local b f') :
    Local b fun n x => f n x + f' n x :=
  ⟨(Known.op .mod (.op .add hf.known hf'.known) (.const 2)).congr fun _ _ _ => by rw [bit_add, ZMod.val_add]⟩

@[locality] theorem mul_bit {f g : ∀ n, X n → F2} (hf : Local b f) (hg : Local b g) : Local b fun n x => f n x * g n x :=
  (natCast (.mul (.bitVal hf) (.bitVal hg))).congr fun _ _ => by rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

end Local
end TriangleKeys
