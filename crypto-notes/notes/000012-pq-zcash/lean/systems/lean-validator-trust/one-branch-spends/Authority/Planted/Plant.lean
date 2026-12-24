import Validator.Planted.PlantedWeak
import Authority.Planted.Data
import Authority.Statement
/-! General lemmas. A tree that ends within T calls; means of sure and void events; the two clauses of Spend. -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator.PlantedCases
attribute [local irreducible] H
def Theft (W : Warden) : Prop := ∀ U (X : World W U), 0 < X.N → X.thf 0 ≤ X.gaps +
  X.T / 2 ^ 125 + 64 * (X.T + U + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + 1025 * X.T / X.N + X.short 6 + X.wide 6 true
def Plans (W : Warden) : Prop := ∀ U (X : World W U), 0 < X.N → X.pr 0 Play.Dev ≤
  X.T / 2 ^ 130 + 32 * (X.T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + X.T / (4 * X.N) + X.short 0 + X.wide 0 false
theorem theft {W} (h : Spend W) : Theft W := fun U X n => (h.2.2.2 U X n).2.2
theorem plans {W} (h : Spend W) : Plans W := fun U X n => (h.2.2.2 U X n).1.2
instance (n) : Nonempty (Wd n) := ⟨⟨zero n, by simp [zero]⟩⟩
instance : Nonempty Luck := ⟨⟨choice inferInstance, choice inferInstance, choice inferInstance, choice inferInstance, choice inferInstance,
  choice inferInstance, choice inferInstance⟩⟩
variable {W : Warden} {U : ℕ} (X : World W U) (n : ℕ)
abbrev Keys (U : ℕ) := Fin U → Wd 32 × Wd 32 × Wd 47
def wrd (k : Keys U) (u : Fin U) : Str := if n < 6 then vk (k u).1 else (k u).2.2.1 ++ [0]
def pl (r : Coin) (k : Keys U) (σ : Req U → Luck) : Play W U := ⟨X.c, X.files, r, wrd n k, .ask [] none fun _ => (X.B r (wrd n k)).play fun q =>
  press (W.dev X.files) n (W.hm X.files) (k q.u).1 (k q.u).2.1 (wrd n k q.u) (σ q) q⟩
theorem avg_le {f g} (h : ∀ r k σ ω τ, f (pl X n r k σ) ω τ ≤ g (pl X n r k σ) ω τ) : X.avg n f ≤ X.avg n g :=
  mean_le fun ⟨⟨r, k, σ⟩, _, τ⟩ => h r k σ _ τ
theorem avg_const (a : ℝ) : X.avg n (fun _ _ _ => a) = a := by
  have : X.avg n (fun _ _ _ => a) = mean fun _ : (Coin × Keys U × (Req U → Luck)) × Tape X.T × (Fin X.N → Tape X.T) => a := rfl
  rw [this, mean, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
theorem avg_eq {f} {a : ℝ} (h : ∀ r k σ ω τ, f (pl X n r k σ) ω τ = a) : X.avg n f = a :=
  le_antisymm ((avg_le X n fun r k σ ω τ => (h r k σ ω τ).le).trans (avg_const X n a).le) ((avg_const X n a).ge.trans (avg_le X n fun r k σ ω τ => (h r k σ ω τ).ge))
theorem pr_one {E} (h : ∀ r k σ ω, E (pl X n r k σ) ω) : X.pr n E = 1 := avg_eq X n fun r k σ ω _ => if_pos (h r k σ ω)
theorem pr_zero {E} (h : ∀ r k σ ω, ¬ E (pl X n r k σ) ω) : X.pr n E = 0 := avg_eq X n fun r k σ ω _ => if_neg (h r k σ ω)
theorem ind_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : (if p then 1 else 0 : ℝ) ≤ if q then 1 else 0 := by
  by_cases a : p
  · simp [a, h a]
  · simp only [a, if_false]; split <;> norm_num
theorem pr_le {E E'} (h : ∀ r k σ ω, E (pl X n r k σ) ω → E' (pl X n r k σ) ω) : X.pr n E ≤ X.pr n E' := avg_le X n fun r k σ ω _ => ind_le (h r k σ ω)
theorem pr_nn (E) : 0 ≤ X.pr n E := (pr_zero X n (E := fun _ _ => False) fun _ _ _ _ => id).ge.trans (pr_le X n fun _ _ _ _ => False.elim)
theorem pr_le1 (E) : X.pr n E ≤ 1 := (pr_le X n fun _ _ _ _ _ => trivial).trans (pr_one X n (E := fun _ _ => True) fun _ _ _ _ => trivial).le
theorem wide_nn (b) : 0 ≤ X.wide n b := (avg_const X n 0).ge.trans (avg_le X n fun _ _ _ _ _ => by split <;> norm_num)
theorem vk_len (z) : (vk z).length = 48 := by
  have : ∀ x, (aes z x).length = 16 := aes_len z
  simp [vk, this, List.range_succ]
theorem wrd_len (k : Keys U) (u) : (wrd n k u).length = 48 := by
  unfold wrd; split
  · exact vk_len _
  · simp [(k u).2.2.2]
/-- The tree ends within j calls, its marks meet M, its output E. -/
inductive Runs {α : Type} (M : Mark → Prop) (E : α → Prop) : ℕ → Q α → Prop
  | done {j a} : E a → Runs M E j (.done a)
  | ask {j p n k} : (∀ m ∈ n, M m) → (∀ a, Runs M E j (k a)) → Runs M E (j + 1) (.ask p n k)
section
variable {α : Type} {M : Mark → Prop} {E : α → Prop}
theorem Runs.go : ∀ (l : List Ans) {j} {t : Q α} (g), Runs M E j t → Runs M E (j - l.length) (t.go l g)
  | [], _, t, _, h => by cases t <;> exact h
  | _ :: _, _, _, _, .done e => .done e
  | a :: l, _, _, _, .ask _ h => by rw [List.length_cons, Nat.add_sub_add_right]; exact go l _ (h _)
theorem Runs.mono {j t} (h : Runs M E j t) : ∀ {i}, j ≤ i → Runs M E i t := by
  induction h with
  | done e => exact fun _ => .done e
  | ask m _ ih => intro i l; obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) l); exact .ask m fun a => ih a (by omega)
theorem Runs.chain {a n e j} (m : ∀ x ∈ n, M x) (h : ∀ y, Runs M E j (e y)) : ∀ k i f r c p d, Runs M E (j + 1 + k) (chainQ a n e k i f r c p d)
  | 0, _, _, _, _, _, _ => .ask m h
  | k + 1, _, _, _, _, _, _ => .ask nofun fun _ => chain m h k _ _ _ _ _ _
theorem Runs.call {a ro d n e j} (l : d.length ≤ 320) (m : ∀ x ∈ n, M x) (h : ∀ y, Runs M E j (e y)) : Runs M E (j + 4) (callQ a ro d n e) :=
  (Runs.chain m h _ _ _ _ _ _ _).mono (by omega)
/-- A press takes at most 16 calls, marks (u, m), and shows as message 2 a value of core (modes below 5) or of expand. -/
theorem Runs.press {U D n hm} {z tn : Wd 32} {Y L} {q : Req U} {e j} (m : ∀ x : Mark, x.m = q.m → M x)
    (h : ∀ y : List Str, (∃ a b c s, y[1]! = if n < 5 then (D.core z q.k s).2.1 a else (D.expand (lk hm q.k Y) a b c s).1) → Runs M E j (e y)) :
    Runs M E (j + 16) (press D n hm z tn Y L q e) := by
  have o : ∀ {c : Prop} [Decidable c] {a b : Q α} {i}, Runs M E i a → Runs M E i b → Runs M E i (ite c a b) := fun a b => by split <;> assumption
  unfold ByteValidator.press
  refine o (.call ?_ nofun fun a => ?_) (.ask nofun fun _ => .ask nofun fun _ => .ask nofun fun _ => .ask nofun fun _ => ?_)
  · simp [zf, zero, z.2, tn.2, q.ty.2, q.k.2, q.m.2, q.aux.2]
  all_goals
    refine .call ?_ (by rintro _ ⟨⟩; exact m _ rfl) fun a => .call ?_ (by rintro _ ⟨⟩; exact m _ rfl) fun b =>
      .call ?_ (by rintro _ ⟨⟩; exact m _ rfl) fun c => h _ ?_
    · simp only [List.length_append, le_len, zero, List.length_replicate, q.ty.2, q.m.2, List.length_take, H_len]; omega
    · simp only [List.length_append, le_len, zero, List.length_replicate, q.ty.2, q.m.2, List.length_take, H_len, List.length_drop, (a 0).2]; omega
    · simp only [List.length_append, le_len, zero, List.length_replicate, q.ty.2, q.m.2, List.length_take, H_len, List.length_drop, (b 0).2]; omega
    by_cases l : n < 5
    · simp only [l, if_true]; exact ⟨_, [], [], _, rfl⟩
    · simp only [l, if_false]; exact ⟨_, _, _, _, rfl⟩
end
theorem runs_out {T} {P : Play W U} {M E} (h : Runs M E T P.t) (ω : Tape T) : E (P.out (.ofFn ω)) ∧ ∀ m, P.Marks ω m → M m := by
  constructor
  · have := h.go (.ofFn ω) fun _ => none
    rw [List.length_ofFn, Nat.sub_self] at this
    unfold Play.out
    generalize P.t.go _ _ = t at this
    cases this; assumption
  · rintro m ⟨j, -, e⟩
    have := h.go ((List.ofFn ω).take j) fun _ => none
    unfold Play.next at e
    generalize P.t.go _ _ = t at this e
    generalize T - _ = i at this
    cases this with
    | done => cases e
    | ask x => exact x _ e
/-- With no press, one output and an empty report, a short or wide tape gives a collision whose two strings lie among the public strings. -/
theorem pairs0 {T} {P : Play W U} {o} (u : Runs (fun _ => False) (· = o) T P.t) (ω : Tape T) {N} (τ : Fin N → Tape T) (b) {ch tx}
    (a : ∀ g, W.run P.c P.files P.r g o.1 = some ⟨[], []⟩) (c : parse P.c o.1 = some ch) (t : txs P.c o.1 = some tx) (h : P.Short ω ∨ P.Wide ω τ b) :
    Pair nmf (o.2.Pub P.c ch tx) := by
  have r : ∀ ω : Tape T, P.Γ.report ω = some ⟨[], []⟩ := fun ω => by
    show W.run P.c P.files P.r _ (P.out (.ofFn ω)).1 = _
    rw [(runs_out u ω).1]; exact a _
  have k1 : ∀ s, P.Named ω s → o.2.Pub P.c ch tx s := by
    rintro s (⟨_, x, _, y, z⟩ | ⟨_, m, _⟩)
    · rw [(runs_out u ω).1] at x y z
      exact Option.mem_unique x c ▸ Option.mem_unique y t ▸ z
    · exact ((runs_out u ω).2 _ m).elim
  have k2 : ∀ (ω : Tape T) s, P.Γ.Known ω s → o.2.Pub P.c ch tx s := by
    rintro ω s ⟨R, m, ⟨_, x, z⟩ | x⟩
    · change _ ∈ parse P.c (P.out (.ofFn ω)).1 at x
      change Chain.Pub P.c _ (P.out (.ofFn ω)).2.notes _ at z
      rw [(runs_out u ω).1] at x z
      exact .chain (Option.mem_unique x c ▸ z)
    · obtain ⟨_, i⟩ := sponge_ne s; obtain ⟨_, j, _⟩ := x _ i; cases (r ω).symm.trans m; cases j
  have k3 : ∀ s, P.Named ω s ∨ (∃ ω', P.Seen ω τ b ω' ∧ P.Γ.Known ω' s) ∨ Spelled 0 (P.Row ω τ) s → o.2.Pub P.c ch tx s := fun s x =>
    x.elim (k1 s) fun x => x.elim (fun ⟨ω', _, x⟩ => k2 ω' s x) fun x => by
      obtain ⟨a, i⟩ := sponge_ne s
      obtain ⟨_, _, _, _, _, _, ⟨-, ⟨R, m, j⟩, -⟩, -⟩ := x a i
      cases (r ω).symm.trans m; cases j
  exact h.elim (fun ⟨s, t, a, b, n, e⟩ => ⟨s, t, a.elim (k1 s) (k2 ω s), b.elim (k1 t) (k2 ω t), n, e⟩) fun ⟨s, t, a, b, n, e⟩ => ⟨s, t, k3 s a, k3 t b, n, nmf_cut e⟩
end ByteValidator.PlantedCases
