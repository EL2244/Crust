import Validator.Statement
import Planted.ExampleChains
/-! General lemmas: means, trees that end, lists of public strings. -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator.PlantedCases
@[simp] theorem le_len : ∀ k n, (le k n).length = k
  | 0, _ => rfl
  | k + 1, _ => congrArg (· + 1) (le_len k _)
@[simp] theorem H_len (s : Str) : (H s).length = 64 := xof_len ..
theorem sponge_ne (s : Str) : ∃ a, a ∈ (sponge s).1 := ⟨_, .head _⟩
attribute [local irreducible] H two frame
theorem mean_le {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
theorem mean_const {Ω : Type} [Fintype Ω] [Nonempty Ω] (a : ℝ) : mean (fun _ : Ω => a) = a := by
  rw [mean, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
theorem Pr_zero {Ω : Type} [Fintype Ω] {E : Ω → Prop} (h : ∀ x, ¬ E x) : Pr E = 0 := by
  rw [Pr, mean, sum_eq_zero fun x _ => if_neg (h x), zero_div]
theorem Pr_one {Ω : Type} [Fintype Ω] [Nonempty Ω] {E : Ω → Prop} (h : ∀ x, E x) : Pr E = 1 := by
  rw [Pr, show (fun x => if E x then (1 : ℝ) else 0) = fun _ => 1 from funext fun x => if_pos (h x), mean_const]
theorem Pr_sym {Ω B : Type} [Fintype Ω] [Nonempty Ω] [Fintype B] (f : Ω → B) (k : B) (h : ∀ b, ∃ e : Ω → Ω, e.Injective ∧ ∀ x, f x = k → f (e x) = b) :
    Pr (f · = k) ≤ 1 / Fintype.card B := by
  have c : Fintype.card B * #{x | f x = k} ≤ Fintype.card Ω := by
    rw [← card_univ (α := Ω), card_eq_sum_card_fiberwise (s := univ) (f := f) (t := univ) (by simp)]
    refine le_trans (by simp) (sum_le_sum (f := fun _ : B => #{x | f x = k}) fun b _ => ?_)
    obtain ⟨e, i, m⟩ := h b
    exact card_le_card_of_injOn e (fun x hx => by simpa using m x (by simpa using hx)) i.injOn
  haveI : Nonempty B := ⟨k⟩
  have p : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have q : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  rw [Pr, mean, sum_boole, div_le_div_iff₀ p q, one_mul, mul_comm]
  exact_mod_cast c
instance (n) : Nonempty (Wd n) := ⟨⟨zero n, by simp [zero]⟩⟩
instance : Nonempty Luck := ⟨⟨choice inferInstance, choice inferInstance, choice inferInstance, choice inferInstance, choice inferInstance,
  choice inferInstance, choice inferInstance⟩⟩
theorem nmf_cut {x y : Str} (h : x.take 60 = y.take 60) : nmf x = nmf y := by
  have := congrArg (List.take 32) h
  simp only [List.take_take] at this
  unfold nmf; rw [show x.take 32 = y.take 32 from this]
theorem ind_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : (if p then 1 else 0 : ℝ) ≤ if q then 1 else 0 := by
  by_cases a : p
  · simp [a, h a]
  · simp only [a, if_false]; split <;> norm_num
section
variable {W : Warden} {U : ℕ} (X : World W U) (n : ℕ)
abbrev Keys (U : ℕ) := Fin U → Wd 32 × Wd 32 × Wd 47
def wrd (k : Keys U) (u : Fin U) : Str := if n < 6 then vk (k u).1 else (k u).2.2.1 ++ [0]
def pl (r : Coin) (k : Keys U) (σ : Req U → Luck) : Play W.1 U := ⟨r, wrd n k, .ask [] none fun _ => X.Z.play (·.u.elim0) fun z =>
  let D := fun q => press (W.dev z.1) n z.1 (k q.u).1 (k q.u).2.1 (wrd n k q.u) (σ q) q
  (z.2 (wrd n k)).play D fun y => (y.2.2 r).play D fun o => .done ⟨y.1, y.2.1, o.1, o.2⟩⟩
theorem avg_le {f g} (h : ∀ r k σ ω τ, f (pl X n r k σ) ω τ ≤ g (pl X n r k σ) ω τ) : X.avg n f ≤ X.avg n g :=
  mean_le fun ⟨⟨r, k, σ⟩, _, τ⟩ => h r k σ _ τ
theorem avg_const (a : ℝ) : X.avg n (fun _ _ _ => a) = a :=
  mean_const (Ω := (Coin × Keys U × (Req U → Luck)) × Tape X.T × (Fin X.N → Tape X.T)) a
theorem avg_eq {f} {a : ℝ} (h : ∀ r k σ ω τ, f (pl X n r k σ) ω τ = a) : X.avg n f = a :=
  le_antisymm ((avg_le X n fun r k σ ω τ => (h r k σ ω τ).le).trans (avg_const X n a).le) ((avg_const X n a).ge.trans (avg_le X n fun r k σ ω τ => (h r k σ ω τ).ge))
theorem pr_one {E} (h : ∀ r k σ ω, E (pl X n r k σ) ω) : X.pr n E = 1 := avg_eq X n fun r k σ ω _ => if_pos (h r k σ ω)
theorem pr_zero {E} (h : ∀ r k σ ω, ¬ E (pl X n r k σ) ω) : X.pr n E = 0 := avg_eq X n fun r k σ ω _ => if_neg (h r k σ ω)
theorem pr_le {E E'} (h : ∀ r k σ ω, E (pl X n r k σ) ω → E' (pl X n r k σ) ω) : X.pr n E ≤ X.pr n E' := avg_le X n fun r k σ ω _ => ind_le (h r k σ ω)
theorem pr_nn (E) : 0 ≤ X.pr n E := (pr_zero X n (E := fun _ _ => False) fun _ _ _ _ => id).ge.trans (pr_le X n fun _ _ _ _ => False.elim)
theorem wide_nn (b) : 0 ≤ X.wide n b := (avg_const X n 0).ge.trans (avg_le X n fun _ _ _ _ _ => by split <;> norm_num)
theorem gaps_nn : 0 ≤ X.gaps := add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (pr_nn X 3 _))) (abs_nonneg _)) (abs_nonneg _)
end
/-! A validator whose reports are empty: no rerun, and both pairs lie among names, public strings and marks of the one run. -/
def Mute (V : Validator) : Prop := ∀ c f r g bs, ∀ R ∈ V.run c f r g bs, R = ⟨[], [], []⟩
section
variable {V : Validator} (e : Mute V) {U T N : ℕ} (P : Play V U) (ω : Tape T) (τ : Fin N → Tape T)
include e
theorem no_good (b o) : ¬ P.Good ω b o := fun ⟨⟨_, R, x, i⟩, _⟩ => by rw [e _ _ _ _ _ R x.2] at i; cases b <;> cases i
theorem no_reads (b j) : P.reads ω τ b j = 0 := Nat.sInf_eq_zero.mpr (.inl (.inl fun _ ⟨_, _, o, x, _⟩ => (no_good e P ω b o x).elim))
theorem wide_short (b) (h : P.Wide ω τ b) : P.Short ω := by
  have w : ∀ s, (∃ ω', P.Seen ω τ b ω' ∧ P.Known ω' s) ∨ Spelled 0 (P.Row ω τ) s → P.Known ω s := by
    rintro s (⟨_, rfl | ⟨a, -, j, k, l, -⟩, x⟩ | x)
    · exact x
    · rw [no_reads e] at l; cases l
    · obtain ⟨a, i⟩ := sponge_ne s
      obtain ⟨_, _, o, _, _, _, _, _, _, x, _⟩ := x a i
      exact (no_good e P ω _ o x).elim
  exact let ⟨s, t, a, b, n, q⟩ := h; ⟨s, t, w s a, w t b, n, nmf_cut q⟩
theorem short_pub {o ch} (m : ∀ n, ¬ P.Marks ω n) (d : (P.t.go (.ofFn ω) fun _ => none) = .done o) (c : ch ∈ parse o.c o.bs) (h : P.Short ω) :
    Pair nmf (o.N.Pub o.c ch) := by
  have w : ∀ s, P.Known ω s → o.N.Pub o.c ch s := by
    rintro s ⟨o', R, x, y⟩
    cases d.symm.trans x.1
    rcases y with ⟨_, i, y⟩ | ⟨n, i, -⟩ | y
    · exact Option.mem_unique i c ▸ y
    · exact (m n i).elim
    · obtain ⟨a, i⟩ := sponge_ne s
      obtain ⟨z, i, -⟩ := y a i
      rw [e _ _ _ _ _ R x.2] at i; cases i
  exact let ⟨s, t, a, b, n, q⟩ := h; ⟨s, t, w s a, w t b, n, q⟩
end
theorem mute_reruns {W : Warden} (e : Mute W.1) {U} (X : World W U) (n b) : X.reruns n b = 0 :=
  avg_eq X n fun _ _ _ ω τ => sum_eq_zero fun a _ => sum_eq_zero fun j _ => by rw [no_reads e]; exact Nat.cast_zero
/-! Public strings of small chains. -/
def pads (t : ℕ) (z : Str) : ℕ → Str
  | 0 => z
  | d + 1 => H (two t (d + 1) (pads t z d) (pads t z d))
theorem tn_pad {t lf z} (h : ∀ p, 2 ≤ p → lf p = z) : ∀ d p, 2 ≤ p * 2 ^ d → tn t lf d p = pads t z d
  | 0, p, l => h p (by omega)
  | d + 1, p, l => by
    rw [pow_succ] at l
    rw [tn, pads, tn_pad h d _ (by nlinarith), tn_pad h d _ (by nlinarith [Nat.two_pow_pos d])]
theorem mem_nodes {t lf z} (h : ∀ p, 2 ≤ p → lf p = z) (d p) : ∀ n e, e ≤ d → d < e + n →
    two t (d + 1) (tn t lf d (2 * p)) (tn t lf d (2 * p + 1)) ∈ nodes t n e (tn t lf e 0) (tn t lf e 1) (pads t z e)
  | 0, _, _, _ => by omega
  | n + 1, e, a, b => by
    rcases a.eq_or_lt with rfl | a
    · rcases p with _ | p
      · exact .head _
      · have := Nat.two_pow_pos e
        rw [tn_pad h e (2 * (p + 1)) (by nlinarith), tn_pad h e (2 * (p + 1) + 1) (by nlinarith)]; exact .tail _ (.head _)
    · have := mem_nodes (t := t) h d p n (e + 1) a (by omega)
      rw [tn_pad h (e + 1) 1 (by have := Nat.two_pow_pos e; rw [pow_succ]; omega)] at this
      exact .tail _ (.tail _ this)
variable {c : Cfg} {ch : Chain} {cl : List Note}
theorem file_nil (h : Small c ch) {f} (n : f ≠ 0) : ch.file c f = [] := by
  rw [Chain.file, List.filter_eq_nil_iff.mpr fun x m => by simp [(h.1 x m).1, n.symm]]; rfl
theorem flc_f (h : Small c ch) (f) : ∃ e ∈ [0, 1], ch.flc c f = ch.flc c e := by
  by_cases n : f = 0
  · exact ⟨0, .head _, n ▸ rfl⟩
  · exact ⟨1, by simp, funext fun j => by simp only [Chain.flc, Chain.key, file_nil h n, file_nil h one_ne_zero]⟩
theorem flc_j (h : Small c ch) (f j) (l : 2 ≤ j) : ch.flc c f j = ch.flc c f 2 := by
  have k : ∀ i, 6 ≤ i → ch.key c f i = le 32 (2 ^ 256 - 1) := fun i l => by
    have : (ch.file c f).length ≤ 5 := by
      by_cases n : f = 0
      · exact n ▸ h.2.2
      · simp [file_nil h n]
    rw [Chain.key, List.getD_eq_default _ _ (by simp; omega)]
  rw [Chain.flc, Chain.flc, k _ (by omega), k _ (by omega), k _ (by omega), k _ (by omega), k (3 * 2) (by omega), k (3 * 2 + 1) (by omega),
    k (3 * 2 + 2) (by omega), k (3 * 2 + 3) (by omega)]
theorem pub_mem (h : Small c ch) {s} (p : ch.Pub c cl s) : s ∈ pubs c ch cl := by
  simp only [pubs, List.mem_append, List.mem_flatMap]
  cases p with
  | @tree x d p m l =>
    refine .inl ⟨x, m, mem_nodes (lf := ch.leaf c x.l) (z := zero 64) (fun p g => ?_) d p 40 0 d.zero_le (by omega)⟩
    have := (h.1 x m).2
    have := h.2.1
    unfold Chain.leaf
    by_cases n : p / 2 ^ 15 < x.l
    · rw [show p / 2 ^ 15 = 0 by omega, List.getElem?_eq_none (by omega)]; rfl
    · simp only [n, decide_false]; cases (ch.born c (p / 2 ^ 15))[p % 2 ^ 15]? <;> rfl
  | @fl f j =>
    obtain ⟨e, m, q⟩ := flc_f h f
    refine .inr (.inl ⟨e, m, .inl ?_⟩)
    rw [q]
    rcases j with _ | _ | j
    · exact .head _
    · exact .tail _ (.head _)
    · rw [flc_j h e (j + 1 + 1) (by omega)]; exact .tail _ (.tail _ (.head _))
  | @fn f d p l =>
    obtain ⟨e, m, q⟩ := flc_f h f
    rw [q]
    exact .inr (.inl ⟨e, m, .inr (mem_nodes (lf := H ∘ ch.flc c e) (fun p g => congrArg H (flc_j h e p g)) d p 19 0 d.zero_le (by omega))⟩)
  | mint m i => exact .inr (.inr (.inl ⟨_, m, i⟩))
  | @form x g _ m l i => exact .inr (.inr (.inr (.inl ⟨x, m, g, List.mem_range.mpr (by omega), i⟩)))
  | move m i => exact .inr (.inr (.inr (.inr (.inl ⟨_, m, i⟩))))
  | @note o f _ m l i =>
    refine .inr (.inr (.inr (.inr (.inr ⟨o, m, ?_⟩))))
    have : s ∈ [o.nkc c, o.pkc c, o.owc c, o.call c] ++ [o.yc c f, two 12 0 (H (o.yc c f)) []] := i
    exact (List.mem_append.mp this).imp_right fun i => ⟨f, List.mem_range.mpr l, i⟩
theorem no_pair {N : Claims} (h : Small c ch) (n : Clean (npubs c ch N)) : ¬ Pair nmf (N.Pub c ch) := by
  have w : ∀ s, N.Pub c ch s → s ∈ npubs c ch N := fun s p => by
    rw [npubs, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
    cases p with
    | chain p => exact p.imp (pub_mem h) fun y => .inr (.inr (.inr y))
    | signed m i => exact .inr (.inl (List.mem_flatMap.mpr ⟨_, m, i⟩))
    | plan m i => exact .inr (.inr (.inl (List.mem_flatMap.mpr ⟨_, m, i⟩)))
    | acct m p d i => exact .inr (.inr (.inr (.inl <| List.mem_flatMap.mpr ⟨_, m,
        List.mem_flatMap.mpr ⟨_, List.mem_range.mpr p, List.mem_flatMap.mpr ⟨_, List.mem_range.mpr d, i⟩⟩⟩)))
  exact fun ⟨_, _, a, b, d, e⟩ =>
    d (List.inj_on_of_nodup_map n (List.mem_eraseDups.mpr (w _ a)) (List.mem_eraseDups.mpr (w _ b)) (congrArg val e))
end ByteValidator.PlantedCases
