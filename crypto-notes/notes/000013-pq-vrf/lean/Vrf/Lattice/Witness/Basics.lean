import Vrf.Lattice.Statement
import Vrf.Lattice.Proof.Bytes.Main
import Quantum.Proof.BaseLaw
import Quantum.Proof.BaseLive
/-! # Witnesses: rules, keys, inhabitants and attackers -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Quantum Vrf.Core Claims

/-! ## Rules and keys -/
/-- The exact rule is precise. Far from the centre a precise rule keeps the lowest coin and drops the highest, so the rules that always
drop or never drop are not precise. -/
def Rules : Prop := (∀ P, Precise P (exactRule P)) ∧ Sets fun P =>
  (∀ rule, Precise P rule → ∀ N ≥ 0, rule N |N| 0 ≠ .drop ∧ rule N |N| (256 ^ P.coin - 1) = .drop) ∧
  ¬ Precise P (fun _ _ _ => .drop) ∧ ¬ Precise P (fun _ _ _ => .away) ∧ ¬ Precise P fun _ _ _ => .back
/-- A key with s_0 of the right weight, and `a` in all other coefficients. -/
def levelKey (P : Params) (a : ℤ) : Secrets P :=
  let v (n) : Vec n := fun _ => .of fun _ => a
  ⟨.of _ fun i => if i < P.weight then 1 else 0, v _, v _, v _, v _, v _, v _, fun _ => v _, fun _ => v _, fun _ => v _, fun _ => v _,
    fun _ => v _, fun _ => v _, fun _ => v _⟩
/-- The premises of Lemmas 4 to 6 on keys hold together, and some ternary keys of the right weight are not short. -/
def Keys : Prop := Sets fun P => ∀ a ∈ [0, 1], let S := levelKey P a; S.Small ∧ S.s0.inner S.s0 = P.weight ∧ (S.Short P.a ↔ a = 0)
/-- Each type that a statement quantifies has a member. -/
def Inhabited : Prop := (Nonempty Params ∧ Nonempty Masked ∧ Nonempty Step6 ∧ Nonempty Rule ∧ Nonempty Input ∧ Nonempty Seed ∧
    Nonempty Output ∧ (∀ r n n', Nonempty (Layer r n n')) ∧ (∀ q m k, Nonempty (Instance q m k)) ∧
    ∀ d n T B, Nonempty (Binding.Decoder d n T B)) ∧
  ∀ P : Params, Nonempty P.Stream ∧ Nonempty (Secrets P) ∧ Nonempty (Shared P) ∧ Nonempty (Head P) ∧ Nonempty (Binding P) ∧
    Nonempty (State P) ∧ Nonempty (SecretKey P) ∧ Nonempty (Verdict P) ∧ Nonempty (Public P) ∧ (∀ c, Nonempty (Reply P c)) ∧
    (∀ α, Nonempty α → Nonempty (Player P α) ∧ Nonempty (Hashing P α)) ∧ ∀ [NeZero P.q] rule, Nonempty (user P rule).Sim

/-! ## Attackers -/
section
variable {I Q α : Type} {R : Q → Type} (w : ℕ) (pt : Fin 2 → Q) (bit : (x : Q) → R x → ZMod 2) (a : α)
abbrev regs (w : ℕ) : Regs := { X := Fin 2, V := ZMod 2, W := Unit, K := w }
/-- A move is a classical call, or a layer in which each of `w` slots reads a bit of the oracle at one of two points. -/
def moves : List (Option Q) → Tree (regs w) Q R α
  | [] => .ret a
  | none :: l => .layer .univ (fun x => .ask (pt x) fun r => .ret (bit _ r)) (moves l)
  | some x :: l => .ask x fun _ => moves l
/-- `d` layers, `h` classical calls at the first point, and `N` calls `y`. -/
def busy (y : Q) (d h N : ℕ) : Attacker I Q R α := ⟨regs w, fun z => if z = 0 then 1 else 0, fun _ =>
  moves w pt bit a (List.replicate d none ++ List.replicate h (some (pt 0)) ++ List.replicate N (some y))⟩
/-- The attacker keeps these counts and all larger ones, and no others. -/
def Uses (A : Attacker I Q R α) (o : Q → Bool) (q d h N : ℕ) : Prop :=
  (∀ q' d' h', A.Caps o 1 q' d' h' ↔ q ≤ q' ∧ d ≤ d' ∧ h ≤ h') ∧ ∀ N', Sends o A.shadow N' ↔ N ≤ N'
end
/-- Some attacker uses `w d` slots in `d` layers, `h` classical calls and `N` messages, for all such counts. -/
def Busy (I Q : Type) (R : Q → Type) (α : Type) (o : Q → Bool) (N : Set ℕ) : Prop :=
  ∀ w d h, ∀ n ∈ N, ∃ A : Attacker I Q R α, Uses A o (w * d) d h n
/-- The attackers of Theorems 1 to 5. -/
def Attackers : Prop := ∀ (P : Params) (rule : Rule), let S := scheme P rule; let H := fun _ : Bytes => P.Stream
  (∀ α, Nonempty α → Busy Unit _ H α (fun _ => true) {0} ∧ Busy (Fin 1 → Bytes) _ (Reply P) α Sum.isLeft .univ ∧
    Busy (Fin 1 → Bytes) _ (Two H (S.system (S.lasting 1 true)).Reply) α Sum.isLeft .univ) ∧
  Busy (Fin 1 → Bytes) _ (user P rule).Tests Prop Sum.isLeft .univ ∧
  ∀ m N, Nonempty N → Busy Unit _ (S.Fixes m N) (Fin m → Option Bytes) Sum.isLeft .univ
def BasicsClaim : Prop := Rules ∧ Keys ∧ Inhabited ∧ Attackers

theorem far {P : Params} {rule : Rule} (h : Precise P rule) (N : ℤ) (u : ℕ) : let η : ℝ := 2⁻¹ ^ (8 * P.coin - 14)
    (u * P.μ / 256 ^ P.coin + 3 * η < 1 → rule N |N| u ≠ .drop) ∧ (1 + 3 * η ≤ u * P.μ / 256 ^ P.coin ∧ away P N |N| ≤ 1 → rule N |N| u = .drop) := by
  obtain ⟨u', a, b, hu, ha, hb, e⟩ := h N |N| u
  rw [back, if_neg fun c => absurd c.2 (not_lt.2 (le_abs_self N))] at hb
  rw [abs_le] at hu ha hb
  rw [e, Step.of]
  refine ⟨fun l => ?_, fun l => ?_⟩ <;> split_ifs <;> first | rfl | (exfalso; linarith [hu.1, hu.2, ha.1, ha.2, hb.1, hb.2, l.1, l.2]) |
    (exfalso; linarith [hu.1, hu.2, ha.1, ha.2, hb.1, hb.2]) | decide
theorem away_le (P : Params) {N : ℤ} (hN : 0 ≤ N) (I : ℤ) : away P N I ≤ 1 := by
  let f (n : ℕ) := g P N I (n + 1)
  have mono {a b : ℤ} (ha : 0 ≤ a) (h : a ≤ b) : g P N I b ≤ g P N I a := by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity))
    have : (0 : ℝ) ≤ N := by exact_mod_cast hN
    have : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    gcongr
  have odd (k : ℕ) : ∑ n ∈ Finset.range (2 * k + 1), (-1) ^ n * f n ≤ f 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have : f (2 * k + 1 + 1) ≤ f (2 * k + 1) := mono (by positivity) (by push_cast; omega)
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [pow_succ, pow_mul] at ih ⊢
      norm_num at ih ⊢; linarith
  have := odd 11; have : f 0 ≤ 1 := (mono le_rfl (by norm_num)).trans (by simp [g]); have : 0 < f 23 := Real.exp_pos _
  show ∑ n ∈ Finset.range (23 + 1), (-1) ^ n * f n ≤ 1
  rw [Finset.sum_range_succ]; norm_num at *; linarith
theorem rules : Rules := by
  have one (P : Params) (l : let η : ℝ := 2⁻¹ ^ (8 * P.coin - 14); 3 * η < 1 ∧ 1 + 3 * η ≤ (256 ^ P.coin - 1 : ℕ) * P.μ / 256 ^ P.coin) :
      (∀ rule, Precise P rule → ∀ N ≥ 0, rule N |N| 0 ≠ .drop ∧ rule N |N| (256 ^ P.coin - 1) = .drop) ∧
      ¬ Precise P (fun _ _ _ => .drop) ∧ ¬ Precise P (fun _ _ _ => .away) ∧ ¬ Precise P fun _ _ _ => .back := by
    refine (and_iff_left_of_imp fun h => ⟨fun p => (h _ p 0 le_rfl).1 rfl, fun p => ?_, fun p => ?_⟩).2 fun rule p N hN =>
      ⟨(far p N 0).1 (by simpa using l.1), (far p N _).2 ⟨l.2, away_le P hN _⟩⟩ <;> cases (h _ p 0 le_rfl).2
  refine ⟨fun P N I u => ⟨_, _, _, ?_, ?_, ?_, rfl⟩, one _ ?_, one _ ?_, one _ ?_, one _ ?_⟩
  iterate 3 simp
  all_goals simp only [Params.μ, tight, cat1, cat3, cat5]; norm_num
theorem keys : Keys := by
  have small (P a) (h : a ∈ [0, 1]) : (levelKey P a).Small := by
    have v : |a| ≤ 1 := by revert a; decide
    refine ⟨fun i k => ?_, ?_⟩
    · simp only [levelKey, Vec.of_apply]; split <;> decide
    · simp [levelKey, Ternary, v]
  have one (P : Params) (w : (levelKey P 0).s0.inner (levelKey P 0).s0 = P.weight) (n : ℤ → ℤ)
      (e : n = fun a : ℤ => P.κ * P.L1.Λ * P.L2.Λ + P.L1.Λ * P.L2.Λ * P.weight +
        P.L2.Λ * ((P.L1.ℓ + 1) * P.n1 * 256 * a ^ 2) + P.L1.Λ * ((P.L2.ℓ + 1) * P.n2 * 256 * a ^ 2))
      (s : P.a * n 0 ≤ P.S ∧ P.S < P.a * n 1) :
      ∀ a ∈ [0, 1], let S := levelKey P a; S.Small ∧ S.s0.inner S.s0 = P.weight ∧ (S.Short P.a ↔ a = 0) := fun a h => by
    have m : (levelKey P a).norm = n a := by
      rw [Secrets.norm, show (levelKey P a).s0 = (levelKey P 0).s0 from rfl, w, e]
      simp [levelKey, Vec.inner]; ring
    refine ⟨small P a h, w, ?_⟩
    rw [Secrets.Short, m]
    rcases List.mem_pair.1 h with rfl | rfl
    exacts [iff_of_true s.1 rfl, iff_of_false (not_le.2 s.2) one_ne_zero]
  refine ⟨one _ (by decide +kernel) _ rfl ?_, one _ (by decide +kernel) _ rfl ?_, one _ (by decide +kernel) _ rfl ?_,
    one _ (by decide +kernel) _ rfl ?_⟩ <;> simp only [Params.a, Params.S, Masked.Λ, tight, cat1, cat3, cat5] <;> norm_num
theorem replies (P : Params) : ∀ c, Nonempty (Reply P c)
  | .inl _ => ⟨0⟩
  | .inr (.output _) | .inr (.act (.corrupt _)) => ⟨none⟩
  | .inr (.act (.prove ..)) => ⟨none, [], none, []⟩
  | .inr (.peek e) => e.elim
theorem inhabited : Inhabited := by
  refine ⟨⟨⟨cat1⟩, ⟨cat1.L1⟩, ⟨cat1, 0, 0⟩, ⟨exactRule cat1⟩, ⟨[], by simp⟩, ⟨0⟩, ⟨0⟩, fun _ _ _ => ⟨0, 0⟩, fun _ _ _ => ⟨0⟩,
    fun _ _ _ _ => ⟨0⟩⟩, fun P => ?_⟩
  let A := Shared.draw P 0; let K := Head.make A (levelKey P 0); let K7 := Binding.make 0 (levelKey P 0)
  exact ⟨⟨0⟩, ⟨levelKey P 0⟩, ⟨A⟩, ⟨K⟩, ⟨K7⟩, ⟨0⟩, ⟨keyOf 0 0 A 0⟩, ⟨.walk⟩, ⟨K, K7, []⟩, replies P,
    fun _ ⟨a⟩ => ⟨⟨fun _ => pure a⟩, ⟨pure a⟩⟩, fun rule => ⟨simulator P rule⟩⟩

section
variable {I Q α β γ : Type} {R : Q → Type} {w : ℕ} {pt : Fin 2 → Q} {bit : (x : Q) → R x → ZMod 2} {a : α} {o : Q → Bool}
theorem caps_moves (hp : ∀ x, o (pt x)) (ne : ∀ x, Nonempty (R x)) (l : List (Option Q)) (q d h : ℕ) :
    (moves w pt bit a l).Caps o (Law.Plain o · 1) q d h ↔
      w * l.count none ≤ q ∧ l.count none ≤ d ∧ l.countP (·.any o) ≤ h := by
  induction l generalizing q d h with
  | nil => simp [moves, Tree.Caps]
  | cons x l ih =>
    cases x with
    | none =>
      have (x : Fin 2) : Law.Plain o (.ask (pt x) fun r => .ret (bit _ r) : Prog Q R (ZMod 2)) 1 := ⟨hp x, one_pos, fun _ => trivial⟩
      simp only [moves, Tree.Caps, ih, this, List.count_cons_self, List.countP_cons, mul_add, Finset.card_univ, Fintype.card_fin]
      simp; omega
    | some x =>
      have := ne x
      simp only [moves, Tree.Caps, ih, forall_const, List.countP_cons, Option.any_some]
      by_cases e : o x <;> simp [e] <;> omega
theorem calls_skip {c : Q → Bool} (ne : ∀ x, Nonempty (R x)) (hc : ∀ x, o x → c x = false) {p : Prog Q R γ} (hp : Live.Marked o p)
    {f : γ → Prog Q R β} {n} {E : Prop} (e : ∀ v, Law.Calls c (f v) n ↔ E) : Law.Calls c (p.bind f) n ↔ E := by
  induction p with
  | ret b => exact e b
  | draw => exact hp.elim
  | ask x k ih =>
    have := ne x
    simp only [Prog.bind, Law.Calls, hc x hp.1, Bool.toNat_false, zero_le, true_and, Nat.sub_zero]
    exact (forall_congr' fun r => ih r (hp.2 r)).trans (forall_const _)
theorem sends_moves (hp : ∀ x, o (pt x)) (ne : ∀ x, Nonempty (R x)) (l : List (Option Q)) (ψ) (n : ℕ) :
    Law.Calls (!o ·) ((moves w pt bit a l).shadow ψ) n ↔ l.countP (·.any (!o ·)) ≤ n := by
  induction l generalizing n ψ with
  | nil => simp [moves, Law.Calls]
  | cons x l ih =>
    cases x with
    | none =>
      refine calls_skip (o := o) ne (fun x h => by simp [h]) (Live.marked_every fun x => by exact ⟨hp x, fun _ => trivial⟩) fun v => ?_
      simp [ih]
    | some x =>
      have := ne x
      simp only [moves, shadow_ask, Law.Calls, ih, forall_const, List.countP_cons, Option.any_some]
      by_cases e : o x <;> simp [e] <;> omega
theorem busy_uses [Nonempty I] (hp : ∀ x, o (pt x)) (ne : ∀ x, Nonempty (R x)) (y : Q) (d h N : ℕ) (hy : N = 0 ∨ o y = false) :
    Uses (busy (I := I) w pt bit a y d h N) o (w * d) d h N := by
  have m : Quantum.mass (S := regs w) (fun z => if z = 0 then 1 else 0) = 1 := by simp [Quantum.mass, apply_ite]
  refine ⟨fun q' d' h' => ?_, fun N' => ?_⟩
  · simp only [Attacker.Caps, Attacker.Meets, busy, m, caps_moves hp ne, forall_const, true_and]
    rcases hy with hy | hy <;> simp [List.count_replicate, List.countP_replicate, hp, hy]
  · simp only [Sends, Attacker.shadow, busy, sends_moves hp ne, forall_const]
    rcases hy with hy | hy <;> simp [List.countP_replicate, hp, hy]
end
/-- The two points are the empty string and a zero byte, and the bit is the parity of the answer's first byte. -/
theorem busy_two {I M α : Type} {L : ℕ} {R : M → Type} [Nonempty I] (ne : ∀ x, Nonempty (R x)) (y : M) (a : α) :
    Busy I _ (Two (fun _ : Bytes => Stream L) R) α Sum.isLeft .univ := fun w d h n _ =>
  ⟨busy w (fun x => .inl (List.replicate x 0)) (fun | .inl _, s => word s 0 1 | .inr _, _ => 0) a (.inr y) d h n,
    busy_uses (fun _ => rfl) (fun | .inl _ => ⟨0⟩ | .inr x => ne x) _ _ _ _ (.inr rfl)⟩
theorem attackers : Attackers := fun P rule =>
  let x : Input := ⟨[], by simp⟩
  ⟨fun _ ⟨a⟩ => ⟨fun w d h n e => ⟨busy w (fun x => List.replicate x 0) (fun _ s => word s 0 1) a [] d h n,
      busy_uses (fun _ => rfl) (fun _ => ⟨0⟩) _ _ _ _ (.inl e)⟩,
    busy_two (fun c => replies P (.inr c)) (.act (.prove 0 x 0)) a, busy_two (fun c => replies P (.inr c)) (.act (.prove 0 x 0)) a⟩,
  busy_two (fun | .inl c => replies P (.inr c) | .inr _ => ⟨none⟩) (.inr (0, x)) True,
  fun _ _ ⟨n⟩ => busy_two (fun _ => ⟨fun _ => x⟩) (fun _ => [], n) fun _ => none⟩
theorem basicsClaim : BasicsClaim := ⟨rules, keys, inhabited, attackers⟩
end Vrf.Lattice.Witness
