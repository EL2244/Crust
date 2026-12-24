import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import SlhCircuit.RegionBitRows
namespace SlhRows
open TowerField
variable {ρ : Nat → K} {u : Nat}
def xs (ρ : Nat → K) : List Nat → Bool | [] => false | a :: l => ((ρ (a / 64)).getLsbD (a % 64) ^^ xs ρ l)
theorem xs_app (a b) : xs ρ (a ++ b) = (xs ρ a ^^ xs ρ b) := by induction a <;> simp_all [xs]
theorem xs_ins (a l) : xs ρ (ins a l) = xs ρ (a :: l) := by
  induction l with
  | nil => rfl
  | cons b l ih => unfold ins; split; rfl; split
                   · subst_vars; simp [xs]
                   · simp only [xs] at *; rw [ih]; cases xs ρ l <;> simp [Bool.xor_comm]
theorem nil_ok {l} (h : nil l = true) : xs ρ l = false := by
  have : ∀ l, xs ρ (l.foldr ins []) = xs ρ l := by intro l; induction l <;> simp_all [xs_ins, xs]
  rw [← this, List.isEmpty_iff.1 h]; rfl
theorem xs_u (h1 : ρ u = -1#64) : xs ρ [64 * u] = true := by simp [xs, h1]
theorem xs_cd (h1 : ρ u = -1#64) (w j) : xs ρ (cd u w j) = (ρ w).getLsbD j := by
  unfold cd; split
  · next h =>
    split
    · subst_vars; rw [xs_u h1, h1]; interval_cases j <;> rfl
    · have a : (64 * w + j) / 64 = w := by omega
      have b : (64 * w + j) % 64 = j := by omega
      simp [xs, a, b]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; rfl
theorem hf_bit (a : K) (o i) (h : i < 32) : (hf a o).getLsbD i = a.getLsbD (o + i) := by simp [hf, h]
theorem X.bt_ok (h1 : ρ u = -1#64) (a : X) : ∀ i, i < 32 → (a.ev ρ).getLsbD i = xs ρ (a.bt u i) := by
  induction a with
  | h w o => intro i h; rw [X.ev, X.bt, xs_cd h1, hf_bit _ _ _ h]
  | k c => intro i h; rw [X.ev, X.bt]; split <;> simp_all [xs_u, xs]
  | x a b p q => intro i h; rw [X.ev, X.bt, xs_app, BitVec.getLsbD_xor, p i h, q i h]
  | rr a n p =>
    intro i h; rw [X.ev, X.bt, ← p _ (Nat.mod_lt _ (by omega)), BitVec.getLsbD_rotateRight]
    by_cases c : i < 32 - n % 32 <;> simp only [c, h, decide_true, decide_false, if_true, if_false, Bool.true_and] <;> congr 1 <;> omega
  | sr a n p => intro i h; rw [X.ev, X.bt, BitVec.getLsbD_ushiftRight]; split; exact p _ ‹_›; rw [BitVec.getLsbD_of_ge _ _ (by omega)]; rfl
  | sl a n p => intro i h; rw [X.ev, X.bt, BitVec.getLsbD_shiftLeft]; split <;> simp [*, xs]; exact p _ (by omega)
  | m a c p => intro i h; rw [X.ev, X.bt, BitVec.getLsbD_and, p i h]; cases c.getLsbD i <;> simp [xs]
theorem Y.bt_ok (h1 : ρ u = -1#64) (a : Y) : ∀ i, i < 64 → (a.ev ρ).getLsbD i = xs ρ (a.bt u i) := by
  induction a with
  | w v => intro i h; rw [Y.ev, Y.bt, xs_cd h1]
  | k c => intro i h; rw [Y.ev, Y.bt]; split <;> simp_all [xs_u, xs]
  | x a b p q => intro i h; rw [Y.ev, Y.bt, xs_app, BitVec.getLsbD_xor, p i h, q i h]
  | sr a n p => intro i h; rw [Y.ev, Y.bt, BitVec.getLsbD_ushiftRight]; split; exact p _ ‹_›; rw [BitVec.getLsbD_of_ge _ _ (by omega)]; rfl
  | bc v j m => intro i h; rw [Y.ev, Y.bt]; cases e : m.getLsbD i <;> cases f : (ρ v).getLsbD j <;> simp only [xs_cd h1, e, f, xs, if_true, if_false, Bool.false_eq_true, BitVec.getLsbD_zero]
  | cat a b => intro i h; rw [Y.ev, Y.bt, BitVec.getLsbD_append]; split; exact X.bt_ok h1 _ _ ‹_›; exact X.bt_ok h1 _ _ (by omega)
theorem btL_ok (h1 : ρ u = -1#64) (f : Lf) (i) (h : i < 64) : (evL ρ f).getLsbD i = xs ρ (btL u f i) := by
  induction f with
  | nil => simp [evL, btL, xs]
  | cons e f ih =>
    rw [evL, btL, xs_app, BitVec.getLsbD_xor, ih]; congr 1
    have : ((ρ e.1 &&& e.2.1).rotateLeft e.2.2).getLsbD i = (ρ e.1 &&& e.2.1).getLsbD ((i + 64 - e.2.2 % 64) % 64) := by
      rw [BitVec.getLsbD_rotateLeft]
      by_cases c : i < e.2.2 % 64 <;> simp only [c, h, decide_true, decide_false, if_true, if_false, Bool.true_and] <;> congr 1 <;> omega
    rw [this, BitVec.getLsbD_and]; cases e.2.1.getLsbD _ <;> simp [xs_cd h1, xs]
theorem eqX_ok (h1 : ρ u = -1#64) {f l a} (hl : l ≤ 32) (h : eqX u f l a = true) : hf (evL ρ f) l = a.ev ρ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := nil_ok (ρ := ρ) (List.all_eq_true.1 h i (List.mem_range.2 hi))
  rw [hf_bit _ _ _ hi, btL_ok h1 _ _ (by omega), X.bt_ok h1 _ _ hi]; rw [xs_app] at this; simpa using this
theorem eqY_ok (h1 : ρ u = -1#64) {f a} (h : eqY u f a = true) : evL ρ f = a.ev ρ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := nil_ok (ρ := ρ) (List.all_eq_true.1 h i (List.mem_range.2 hi))
  rw [btL_ok h1 _ _ hi, Y.bt_ok h1 _ _ hi]; rw [xs_app] at this; simpa using this
theorem hf_and (a b : K) (l) : hf (a &&& b) l = hf a l &&& hf b l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [hf_bit _ _ _ hi, BitVec.getLsbD_and]
theorem adder (o a b : W) (h : ((o ^^^ b) &&& 0x7fffffff) &&& (o ^^^ a) = ((o ^^^ b ^^^ a) &&& 0x7fffffff) ^^^ (o ^^^ b ^^^ a).rotateRight 1) : o = a + b := by
  have L : ∀ i, i < 31 → (0x7fffffff : W).getLsbD i = true := by decide
  have c : ∀ i, i < 32 → (o ^^^ b ^^^ a).getLsbD i = BitVec.carry i a b false := by
    intro i; induction i with
    | zero =>
      intro _; have := congrArg (·.getLsbD 31) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor (x := _ &&& _), show (0x7fffffff : W).getLsbD 31 = false from rfl] at this
      simpa using this.symm
    | succ i ih =>
      intro hi; have := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor (x := _ &&& _), L i (by omega), show i < 32 - 1 % 32 by omega, decide_true, if_true, show 1 % 32 + i = i + 1 by omega] at this
      rw [BitVec.carry_succ, ← ih (by omega)]; generalize (o ^^^ b ^^^ a).getLsbD (i + 1) = t at *
      simp only [BitVec.getLsbD_xor] at *; revert this t; cases o.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, ← c i hi]; simp only [BitVec.getLsbD_xor]; cases o.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
theorem xor_mv {n} {a b c : BitVec n} (h : a = b ^^^ c) : b = a ^^^ c := by rw [h, BitVec.xor_assoc]; simp
theorem isSum_ok (h1 : ρ u = -1#64) {l o a b r} (hl : l ≤ 32) (h : isSum u l o a b r = true) (hr : r.Holds ρ) : o.ev ρ = a.ev ρ + b.ev ρ := by
  simp only [isSum, Bool.and_eq_true] at h
  have := congrArg (hf · l) hr
  simp only [hf_and, eqX_ok h1 hl h.1.1, eqX_ok h1 hl h.1.2, eqX_ok h1 hl h.2, X.ev] at this
  exact adder _ _ _ this
/-! Hoare rules -/
def Ok {σ α} (I : σ → Prop) (m : StateT σ Option α) (P : α → Prop) : Prop := ∀ s a t, I s → m s = some (a, t) → P a ∧ I t
section
variable {σ α β : Type} {I : σ → Prop}
theorem Ok.bind {m : StateT σ Option α} {f : α → StateT σ Option β} {P Q} (h : Ok I m P) (g : ∀ a, P a → Ok I (f a) Q) : Ok I (m >>= f) Q := by
  intro s b t hs e
  cases k : m s with
  | none => simp [Bind.bind, StateT.bind, k] at e
  | some p => simp [Bind.bind, StateT.bind, k] at e; exact g _ (h s p.1 p.2 hs k).1 _ _ _ (h s p.1 p.2 hs k).2 e
theorem Ok.pure {a : α} {P} (h : P a) : Ok I (pure a) P := by intro s b t hs e; cases e; exact ⟨h, hs⟩
theorem Ok.imp {m : StateT σ Option α} {P Q} (h : Ok I m P) (g : ∀ a, P a → Q a) : Ok I m Q := fun s a t hs e => ⟨g _ (h s a t hs e).1, (h s a t hs e).2⟩
theorem need_ok {b} : Ok I (need b) fun _ => b = true := by intro s a t hs e; unfold need at e; split at e <;> cases e; exact ⟨‹_›, hs⟩
theorem each_ok {f : α → StateT σ Option Unit} {P : α → Prop} (h : ∀ a, Ok I (f a) fun _ => P a) (l) : Ok I (each f l) fun _ => ∀ a ∈ l, P a := by
  induction l with
  | nil => exact .pure (by simp)
  | cons a l ih => exact .bind (h a) fun _ p => ih.imp fun _ q => by simpa using ⟨p, q⟩
theorem Ok.all {ι} {m : StateT σ Option α} {C : ι → Prop} {P : ι → α → Prop} (h0 : Ok I m fun _ => True) (h : ∀ i, C i → Ok I m (P i)) : Ok I m fun a => ∀ i, C i → P i a :=
  fun s a t hs e => ⟨fun i c => (h i c s a t hs e).1, (h0 s a t hs e).2⟩
end
abbrev Hs (ρ : Nat → K) (rs : List Row) : Prop := ∀ r ∈ rs, r.Holds ρ
theorem nextR_ok {p} {P : Nat → Prop} (h : ∀ r, p r = true → r.Holds ρ → P r.o) : Ok (Hs ρ) (nextR p) P := by
  intro s a t hs e; unfold nextR at e; split at e
  · split at e <;> cases e; exact ⟨h _ ‹_› (hs _ (by simp)), fun r m => hs r (by simp [m])⟩
  · cases e
theorem both_ok {f} {P : Nat → Prop} (h0 : Ok (Hs ρ) (f 0) fun _ => P 0) (h1 : Ok (Hs ρ) (f 32) fun _ => P 32) : Ok (Hs ρ) (both f) fun _ => P 0 ∧ P 32 := by
  intro s a t hs e; unfold both at e; split at e
  · next p k => exact ⟨⟨(h0 s p.1 p.2 hs k).1, (h1 s a t hs e).1⟩, (h1 s a t hs e).2⟩
  · cases e
theorem skip_ok (n) : Ok (Hs ρ) (skip n) fun _ => True := by
  induction n with
  | zero => exact .pure trivial
  | succ n ih => exact .bind (nextR_ok (P := fun _ => True) fun _ _ _ => trivial) fun _ _ => ih
variable (h1 : ρ u = -1#64) {l : Nat} (hl : l ≤ 32)
include h1
theorem and64_ok {a b c} : Ok (Hs ρ) (and64 u a b c) fun o => ρ o = (a.ev ρ &&& b.ev ρ) ^^^ c.ev ρ :=
  nextR_ok fun r h hr => by
    simp only [Bool.and_eq_true] at h; unfold Row.Holds at hr; rw [eqY_ok h1 h.1.1, eqY_ok h1 h.1.2, eqY_ok h1 h.2] at hr; exact xor_mv hr
theorem add2_ok {a b} : Ok (Hs ρ) (add2 u a b) fun o => hf (ρ o) 0 = (a 0).ev ρ + (b 0).ev ρ ∧ hf (ρ o) 32 = (a 32).ev ρ + (b 32).ev ρ :=
  nextR_ok fun r h hr => by simp only [Bool.and_eq_true] at h; exact ⟨isSum_ok h1 (by omega) h.1 hr, isSum_ok h1 (by omega) h.2 hr⟩
include hl
theorem add_ok {a b} : Ok (Hs ρ) (add u l a b) fun o => o.ev ρ = a.ev ρ + b.ev ρ := .bind (nextR_ok fun _ h hr => isSum_ok h1 hl h hr) fun _ h => .pure h
theorem outSum_ok {o a b} : Ok (Hs ρ) (outSum u l o a b) fun _ => o.ev ρ = a.ev ρ + b.ev ρ := nextR_ok fun _ h hr => isSum_ok h1 hl h hr
theorem and_ok {a b c} : Ok (Hs ρ) (and u l a b c) fun o => o.ev ρ = (a.ev ρ &&& b.ev ρ) ^^^ c.ev ρ :=
  .bind (nextR_ok (P := fun o => (X.h o l).ev ρ = _) fun r h hr => by
    simp only [Bool.and_eq_true] at h; have := congrArg (hf · l) hr
    simp only [hf_and, eqX_ok h1 hl h.1.1, eqX_ok h1 hl h.1.2, eqX_ok h1 hl h.2] at this; exact xor_mv this) fun _ h => .pure h
end SlhRows
