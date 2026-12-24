import LayeredJoinShapes

/-! Sumcheck rounds of any arity: rounds on a digit that send values, rounds that fold the Frobenius powers of a packed symbol,
halvings of an inner product, and the last round of a layer. Signs are written as in characteristic 0; read - as + in characteristic 2. -/
open Polynomial Finset
namespace SampledLists.TerminalLayers
open Pt
open UniformProbability (Pr Pr_mono Pr_false)
variable {K : Type} [Field K] [Fintype K]
local notation "q" => (Fintype.card K : ℚ)

/-- a false claim A ends in S (round by round), a true one in C -/
def Red {O : Type} (t : Pt O) (A : Prop) (S C : O → Prop) : Prop := (¬ A → Holds S t) ∧ (A → Wins C t)
abbrev Rd1 {O : Type} (t : Pt O) (A : Prop) (B : O → Prop) : Prop := Red t A (fun o => ¬ B o) B
section
variable {O O' : Type} {t : Pt O} {A : Prop} {B : O → Prop} {S C : O' → Prop}
theorem Red.bind {f : O → Pt O'} (h : Rd1 t A B) (k : ∀ o, Red (f o) (B o) S C) : Red (t.bind f) A S C :=
  ⟨fun a => (h.1 a).bind fun o b => (k o).1 b, fun a => (h.2 a).bind fun o b => (k o).2 b⟩
theorem Red.iff {A' S C} (h : Red t A S C) (e : A' ↔ A) : Red t A' S C := propext e ▸ h
theorem Red.ret {o : O} (h : A ↔ B o) : Rd1 (ret o) A B := ⟨fun a => .ret (h.not.1 a), fun a => .ret (h.1 a)⟩
theorem Red.round {ε M Cn} [Fintype Cn] {k : M → Cn → Pt O'} (B : M → Cn → Prop) (h1 : ¬ A → ∀ m, Pr (B m) ≤ ε)
    (h2 : A → ∃ m, ∀ c, B m c) (h : ∀ m c, Red (k m c) (B m c) S C) : Red (round ε M Cn inferInstance k) A S C :=
  ⟨fun a => .round B (h1 a) fun m c b => (h m c).1 b, fun a => let ⟨m, b⟩ := h2 a; .round m fun c => (h m c).2 (b c)⟩
theorem lab_triv {L} (h : LabS L t) (hL : ∀ ε ∈ L, 0 ≤ ε) : Holds (fun _ => True) t := by
  induction h with
  | ret => exact .ret trivial
  | round a _ ih => exact .round (fun _ _ => False) (fun _ => by rw [Pr_false (by simp)]; exact hL _ a) fun m c _ => ih m c
end
lemma Pr_fst {A B : Type} [Fintype A] [Fintype B] (p : A → Prop) : Pr (fun c : A × B => p c.1) ≤ Pr p :=
  by simpa using Pr_step p (fun c : A × B => p c.1) (c := 0) le_rfl fun _ h => (Pr_false fun _ => h).le

section Digits
variable (pt : ℕ → K)
noncomputable def lagP (n : ℕ) (u : Fin (n + 1)) : K[X] := Lagrange.basis univ (fun i : Fin (n + 1) => pt i) u
noncomputable def lag (n : ℕ) (x : K) (u : Fin (n + 1)) : K := (lagP pt n u).eval x
variable {pt} {N n : ℕ} (hp : Set.InjOn pt (Set.Iic N)) (hn : n ≤ N)
include hp hn
lemma pinj : Set.InjOn (fun i : Fin (n + 1) => pt i) (univ : Finset (Fin (n + 1))) := fun a _ b _ e =>
  Fin.ext (hp (by have := a.2; simp; omega) (by have := b.2; simp; omega) e)
lemma lag_deg (u) : (lagP pt n u).natDegree ≤ n := by
  rw [lagP, Lagrange.natDegree_basis (pinj hp hn) (mem_univ _)]; simp
lemma lag_node (t u : Fin (n + 1)) : lag pt n (pt t) u = if u = t then 1 else 0 := by
  split_ifs with h
  · exact h ▸ Lagrange.eval_basis_self (pinj hp hn) (mem_univ _)
  · exact Lagrange.eval_basis_of_ne (v := fun i : Fin (n + 1) => pt i) h (mem_univ _)
lemma lag_int {g : K[X]} (hg : g.natDegree ≤ n) (x) : ∑ u, lag pt n x u * g.eval (pt u) = g.eval x := by
  conv_rhs => rw [Lagrange.eq_interpolate (f := g) (pinj hp hn) (degree_le_natDegree.trans_lt (by simp; norm_cast; omega))]
  simp [lag, lagP, eval_finsetSum, mul_comm]
lemma vals {g : K[X]} (hg : g.natDegree ≤ n) {w : Fin (n + 1) → K} (h : ¬ ∀ u, w u = g.eval (pt u)) :
    Pr (fun x => ∑ u, lag pt n x u * w u = g.eval x) ≤ n / q := by
  refine le_trans (Pr_mono fun x e => ?_) (Pr_poly (g := ∑ u, lagP pt n u * C (w u) - g) (fun z => h fun t => ?_)
    ((natDegree_sub_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun u _ =>
      (natDegree_mul_C_le _ _).trans (lag_deg hp hn u)) hg)))
  · simpa [eval_finsetSum, lag, sub_eq_zero] using e
  · have := congrArg (eval (pt t)) (sub_eq_zero.1 z)
    simp only [eval_finsetSum, eval_mul, eval_C] at this
    rw [← this]; simp [← lag.eq_1, lag_node hp hn]
omit hp hn

variable {V Φ : Type} [AddCommGroup V] [Module K V] [AddCommGroup Φ] [Module K Φ]
/-- P has degree ≤ e: substituting polynomials of degree ≤ d gives a polynomial of degree ≤ e d -/
def Dg (P : V → K) (e : ℕ) : Prop := ∀ n d (g : Fin n → K[X]) (T : Fin n → V), (∀ u, (g u).natDegree ≤ d) →
  ∃ h : K[X], h.natDegree ≤ e * d ∧ ∀ x, P (∑ u, (g u).eval x • T u) = h.eval x
lemma Dg.lin (L : V →ₗ[K] K) : Dg L 1 := fun _ _ g T h => ⟨∑ u, g u * C (L (T u)),
  natDegree_sum_le_of_forall_le _ _ fun u _ => (natDegree_mul_C_le _ _).trans (by simpa using h u),
  fun x => by simp [eval_finsetSum]⟩
lemma Dg.const (c : K) : Dg (fun _ : V => c) 0 := fun _ _ _ _ _ => ⟨C c, by simp, by simp⟩
variable {P P' : V → K} {e e' : ℕ}
lemma Dg.mono (h : Dg P e) (l : e ≤ e') : Dg P e' := fun n d g T a =>
  let ⟨p, b, c⟩ := h n d g T a; ⟨p, b.trans (Nat.mul_le_mul_right _ l), c⟩
lemma Dg.add (h : Dg P e) (h' : Dg P' e) : Dg (fun a => P a + P' a) e := fun n d g T a =>
  let ⟨p, b, c⟩ := h n d g T a; let ⟨p', b', c'⟩ := h' n d g T a
  ⟨p + p', (natDegree_add_le _ _).trans (max_le b b'), fun x => by simp [c, c']⟩
lemma Dg.mul (h : Dg P e) (h' : Dg P' e') : Dg (fun a => P a * P' a) (e + e') := fun n d g T a =>
  let ⟨p, b, c⟩ := h n d g T a; let ⟨p', b', c'⟩ := h' n d g T a
  ⟨p * p', natDegree_mul_le.trans (by rw [add_mul]; exact add_le_add b b'), fun x => by simp [c, c']⟩
lemma Dg.smul (c : K) (h : Dg P e) : Dg (fun a => c * P a) e := ((Dg.const c).mul h).mono (by simp)
lemma Dg.sum {I : Type} (S : Finset I) {P : I → V → K} (h : ∀ i, Dg (P i) e) : Dg (fun a => ∑ i ∈ S, P i a) e :=
  fun n d g T a => by
    choose p b c using fun i => h i n d g T a
    exact ⟨∑ i ∈ S, p i, natDegree_sum_le_of_forall_le _ _ fun i _ => b i, fun x => by simp [c, eval_finsetSum]⟩
lemma Dg.comp (h : Dg P e) (L : Φ →ₗ[K] V) : Dg (fun a => P (L a)) e := fun n d g T a => by
  simpa only [map_sum, map_smul] using h n d g (fun u => L (T u)) a
lemma Dg.pi {I : Type} [Fintype I] (h : Dg P e) (w : I → K) : Dg (fun T : I → V => ∑ i, w i * P (T i)) e :=
  .sum _ fun i => (h.comp (LinearMap.proj (R := K) (φ := fun _ => V) i)).smul _

/-- digits of arity a + 1, the first is folded first -/
def Grid : List ℕ → Type
  | [] => Unit
  | a :: l => Fin (a + 1) × Grid l
instance Grid.fin : ∀ l, Fintype (Grid l)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: l => @instFintypeProd _ _ _ (Grid.fin l)
def wt : (l : List ℕ) → (ℕ → ℕ → K) → Grid l → K
  | [], _, _ => 1
  | _ :: l, τ, c => τ 0 c.1 * wt l (fun d => τ (d + 1)) c.2
lemma wt_one : ∀ l c, wt l (fun _ _ => (1 : K)) c = 1
  | [], _ => rfl
  | _ :: l, c => by rw [wt, wt_one l, one_mul]
lemma sum_nil {A : Type} [AddCommMonoid A] (f : Grid [] → A) : ∑ c, f c = f () := Fintype.sum_unique (ι := Unit) f
lemma sum_cons {A : Type} [AddCommMonoid A] {a l} (f : Grid (a :: l) → A) : ∑ c, f c = ∑ c : Grid l, ∑ u : Fin (a + 1), f (u, c) :=
  Fintype.sum_prod_type_right (α₁ := Fin (a + 1)) (α₂ := Grid l) f
variable (pt e) (Z : Type) [Fintype Z]
noncomputable def dup (a : ℕ) (τ : ℕ → K) (pd : ℕ → Φ) (s : K × Φ) (m : Fin n → K) (x : K) : K × Φ :=
  lag pt n x 0 • s + ∑ t : Fin n, (lag pt n x t.succ - lag pt n x 0 * if t.1 < a then τ (t + 1) else 0) • (m t, pd t)
/-- h(1..ea) is sent plus pads, h(0) follows from the weighted sum.  State (v, weights of the pads); every draw also gives z ∈ Z, the last is kept -/
noncomputable def digits : (l : List ℕ) → (τ : ℕ → ℕ → K) → (pd : ℕ → ℕ → Φ) → K × Φ → Z → Pt ((Grid l → K) × (K × Φ) × Z)
  | [], _, _, s, z => ret (fun _ => 1, s, z)
  | a :: l, τ, pd, s, _ => round ((e * a : ℕ) / q) (Fin (e * a) → K) (K × Z) inferInstance fun m x =>
      (digits l (fun d => τ (d + 1)) (fun d => pd (d + 1)) (dup pt a (τ 0) (pd 0) s m x.1) x.2).bind
      fun o => ret (fun c => lag pt a x.1 c.1 * o.1 c.2, o.2)
variable {pt e Z}
lemma lab_digits {L} : ∀ l τ (pd : ℕ → ℕ → Φ) s z, (∀ a ∈ l, ((e * a : ℕ) : ℚ) / q ∈ L) → LabS L (digits pt e Z l τ pd s z)
  | [], _, _, _, _, _ => .ret
  | a :: l, _, _, _, _, h => .round (h a (by simp)) fun _ _ => (lab_digits l _ _ _ _ fun b k => h b (by simp [k])).bind fun _ => .ret
lemma fold_cons {a l} (w : Fin (a + 1) → K) (w' : Grid l → K) (T : Grid (a :: l) → V) :
    ∑ c : Grid (a :: l), (w c.1 * w' c.2) • T c = ∑ c, w' c • ∑ u, w u • T (u, c) := by
  simp only [sum_cons, smul_sum, smul_smul, mul_comm]
include hp
theorem digits_rd (hP : Dg P e) (he : 1 ≤ e) (ev : Φ →ₗ[K] K) : ∀ l τ pd (s : K × Φ) z (T : Grid l → V), (∀ a ∈ l, e * a ≤ N) → (∀ d, τ d 0 = 1) →
    Rd1 (digits pt e Z l τ pd s z) (s.1 = ∑ c, wt l τ c * P (T c) + ev s.2) fun o => o.2.1.1 = P (∑ c, o.1 c • T c) + ev o.2.1.2
  | [], _, _, _, _, _, _, _ => .ret (by simp [sum_nil, wt])
  | a :: l, τ, pd, s, _, T, h, h0 => by
    have n1 := h a (by simp)
    have n0 : a ≤ e * a := Nat.le_mul_of_pos_left _ he
    obtain ⟨g, g1, g2⟩ := hP.pi (wt l fun d => τ (d + 1)) _ a (lagP pt a) (fun u c => T (u, c)) (lag_deg hp (n0.trans n1))
    simp only [Finset.sum_apply, Pi.smul_apply] at g2
    have tv : ∑ c, wt (a :: l) τ c * P (T c) = g.eval (pt 0) +
        ∑ t : Fin (e * a), (if t.1 < a then τ 0 (t + 1) else 0) * g.eval (pt (t + 1)) := by
      have : ∀ u : Fin (a + 1), g.eval (pt u) = ∑ c, wt l (fun d => τ (d + 1)) c * P (T (u, c)) := fun u => by
        rw [← g2]; simp [← lag.eq_1, lag_node hp (n0.trans n1)]
      rw [sum_cons, sum_comm, ← Finset.sum_range fun t => (if t < a then τ 0 (t + 1) else 0) * g.eval (pt (t + 1)),
        ← sum_subset (range_subset_range.2 n0) fun t _ k => by simp_all, Finset.sum_range, Fin.sum_univ_succ]
      simp only [wt, mul_assoc, ← mul_sum, ← this]
      simp [h0]
    let w : (Fin (e * a) → K) → Fin (e * a + 1) → K := fun m => Fin.cons (s.1 - ev s.2 -
      ∑ t : Fin (e * a), (if t.1 < a then τ 0 (t + 1) else 0) * (m t - ev (pd 0 t))) fun t => m t - ev (pd 0 t)
    refine .round (fun m x => ∑ u, lag pt _ x.1 u * w m u = g.eval x.1)
      (fun k m => (Pr_fst fun x => ∑ u, lag pt _ x u * w m u = g.eval x).trans (vals hp n1 g1 fun y => k ?_))
      (fun k => ⟨fun t => g.eval (pt (t + 1)) + ev (pd 0 t), fun x => ?_⟩) fun m x => .bind (.iff
        (digits_rd hP he ev l _ _ _ _ (fun c => ∑ u, lag pt a x.1 u • T (u, c)) (fun b k => h b (by simp [k]))
          fun d => h0 _) <| by
        simp only [lag.eq_1 pt a, g2]
        simp only [dup, Fin.sum_univ_succ, w, Fin.cons_zero, Fin.cons_succ, Prod.fst_add, Prod.snd_add, Prod.fst_sum,
          Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, map_add, map_sum, map_smul, smul_eq_mul, mul_sub, sub_mul, sum_sub_distrib,
          mul_sum, mul_assoc]
        constructor <;> intro y <;> linear_combination y) fun o => .ret (by rw [fold_cons])
    · have y0 := y 0
      have y1 := fun t => y (Fin.succ t)
      simp only [w, Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero] at y0 y1
      simp only [y1] at y0
      rw [tv]; linear_combination y0
    · rw [← lag_int hp n1 g1]
      refine sum_congr rfl fun u _ => congrArg _ (Fin.cases ?_ (fun t => by simp [w]) u)
      simp only [w, Fin.cons_zero, add_sub_cancel_right, Fin.val_zero]
      rw [tv] at k; linear_combination k

/-- a nonzero table stays nonzero, then meets the coin z of the last draw -/
theorem digits_alive {I : Type} (he : 2 ≤ e) (β : (I → K) → Z → K) (hβ : ∀ w ≠ 0, ∀ y, Pr (fun z => β w z = y) ≤ 1 / q) :
    ∀ l τ (pd : ℕ → ℕ → Φ) s z (T : Grid l → I → K) (f : (Grid l → K) → K × Φ → K), (∀ a ∈ l, 1 ≤ a ∧ a ≤ N) → T ≠ 0 →
    (l = [] → β (∑ c, T c) z ≠ f (fun _ => 1) s) → Holds (fun o => β (∑ c, o.1 c • T c) o.2.2 ≠ f o.1 o.2.1) (digits pt e Z l τ pd s z)
  | [], _, _, _, _, _, _, _, _, k => .ret (by simpa using k rfl)
  | a :: l, τ, pd, s, _, T, f, h, hT, _ => by
    obtain ⟨a1, a2⟩ := h a (by simp)
    let T' := fun x (c : Grid l) => ∑ u, lag pt a x u • T (u, c)
    refine .round (fun m x => T' x.1 = 0 ∨ l = [] ∧ β (∑ c, T' x.1 c) x.2 = f (fun c => lag pt a x.1 c.1 * 1) (dup pt a (τ 0) (pd 0) s m x.1))
      (fun m => ?_) fun m x k => (digits_alive he β hβ l _ _ _ _ (T' x.1) (fun w => f fun c => lag pt a x.1 c.1 * w c.2)
        (fun b k => h b (by simp [k])) (not_or.1 k).1 fun y z => k (.inr ⟨y, z⟩)).bind fun o y => .ret (by rwa [fold_cons])
    suffices ∀ F : K → K, Pr (fun x : K × Z => T' x.1 = 0 ∨ l = [] ∧ β (∑ c, T' x.1 c) x.2 = F x.1) ≤ (e * a : ℕ) / q from
      this fun x => f (fun c => lag pt a x c.1 * 1) (dup pt a (τ 0) (pd 0) s m x)
    intro F
    refine le_trans (Pr_step (fun x => T' x = 0) (fun x : K × Z => T' x.1 = 0 ∨ l = [] ∧ β (∑ c, T' x.1 c) x.2 = F x.1) (c := 1 / q) (by positivity) fun x k => ?_) ?_
    · by_cases y : l = []
      · subst y
        refine le_trans (Pr_mono fun z b => (b.resolve_left k).2) (hβ (∑ c, T' x c) (fun b => k (funext fun _ => ?_)) (F x))
        rw [sum_nil] at b; exact b
      · rw [Pr_false fun z b => y (b.resolve_left k).1]; positivity
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hT
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    have := (Pr_mono fun x (k : T' x = 0) => by simpa [T'] using congrFun (congrFun k c.2) i).trans
      (vals hp a2 (g := 0) (by simp) (w := fun u => T (u, c.2) i) fun y => hi ((y c.1).trans eval_zero))
    refine (add_le_add this le_rfl).trans ?_
    rw [← add_div]; gcongr; norm_cast; nlinarith
end Digits

/-- sizes: T ≤ (a+1) h at each step (a, h), ending at m -/
def Steps (m : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | T, [] => T = m
  | T, s :: t => T ≤ (s.1 + 1) * s.2 ∧ Steps m s.2 t
instance Steps.dec (m) : ∀ T l, Decidable (Steps m T l)
  | T, [] => inferInstanceAs (Decidable (T = m))
  | _, s :: t => @instDecidableAnd _ _ _ (Steps.dec m s.2 t)
lemma sum_blk {T a h : ℕ} (l : T ≤ (a + 1) * h) (f : ℕ → K) (z : ∀ o, T ≤ o → f o = 0) :
    ∑ o ∈ range T, f o = ∑ o ∈ range h, ∑ j : Fin (a + 1), f (j * h + o) := by
  rw [sum_subset (range_subset_range.2 l) fun o _ c => z o (by simpa using c), sum_comm,
    ← Finset.sum_range fun j => ∑ o ∈ range h, f (j * h + o)]
  generalize a + 1 = n
  induction n with
  | zero => simp
  | succ n ih => rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ]
lemma dm {j h o : ℕ} (c : o ∈ range h) : (j * h + o) / h = j ∧ (j * h + o) % h = o := by
  have := mem_range.1 c
  rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt this, Nat.mul_add_mod, Nat.mod_eq_of_lt this]; simp
def ext {n : ℕ} (f : Fin n → K) (i : ℕ) : K := if h : i < n then f ⟨i, h⟩ else 0
@[simp] lemma ext_val {n : ℕ} (f : Fin n → K) (i : Fin n) : ext f i = f i := dite_eq_left i.2

section Desc
variable (fr : RingAut K)
/-- Frobenius descent: send the a sums of blocks 1..a → ρ_1..ρ_a; returns (weights, final value) -/
def desc : List (ℕ × ℕ) → K → Pt ((ℕ → K) × K)
  | [], v => ret (fun _ => 1, v)
  | s :: t, v => round (1 / q) (Fin s.1 → K) (Fin s.1 → K) inferInstance fun m ρ =>
      (desc t (v + ∑ j : Fin s.1, (ρ j * (fr⁻¹ ^ ((j + 1) * s.2)) (m j) - m j))).bind fun o =>
      ret (fun n => o.1 (n % s.2) * (fr⁻¹ ^ (n % s.2)) (ext (Fin.cons 1 ρ) (n / s.2)), o.2)
lemma lab_desc {L} (h : 1 / q ∈ L) : ∀ l v, LabS L (desc fr l v)
  | [], _ => .ret
  | _ :: t, _ => .round h fun _ _ => (lab_desc h t _).bind fun _ => .ret
theorem desc_rd (r : K) : ∀ l T v (Q : ℕ → K), Steps 1 T l → (∀ o, T ≤ o → Q o = 0) →
    Rd1 (desc fr l v) (v = ∑ o ∈ range T, Q o + r) fun o => o.2 = ∑ n ∈ range T, o.1 n * (fr⁻¹ ^ n) (Q n) + r
  | [], _, _, _, rfl, _ => .ret (by simp only [range_one, sum_singleton, one_mul, pow_zero]; rfl)
  | (a, h) :: t, T, v, Q, ⟨b, c⟩, z => by
    classical
    let m0 : Fin a → K := fun j => ∑ o ∈ range h, Q ((j + 1) * h + o)
    have e : ∑ o ∈ range T, Q o = ∑ o ∈ range h, Q o + ∑ j, m0 j := by
      rw [sum_blk b Q z, sum_comm, Fin.sum_univ_succ]; simp [m0]
    refine .round (fun m ρ => ∑ j, ρ j * (fr⁻¹ ^ ((j + 1) * h)) (m j - m0 j) = ∑ o ∈ range h, Q o + ∑ j, m j + r - v)
      (fun k m => Pr_aff (by_contra fun y => k ?_)) (fun k => ⟨m0, fun ρ => by simp [k, e]⟩) fun m ρ => .bind (by
        convert desc_rd r t h _ (fun o => if o < h then ∑ j : Fin (a + 1), (Fin.cons 1 ρ : Fin _ → K) j *
          (fr⁻¹ ^ (j * h)) (Q (j * h + o)) else 0) c fun o y => ite_eq_right (by omega) using 1
        rw [sum_congr (s₁ := range h) (f := fun o => ite _ _ _) (g := fun o => Q o + ∑ j : Fin a, ρ j * (fr⁻¹ ^ ((j + 1) * h)) (Q ((j + 1) * h + o))) rfl
          fun o y => by rw [ite_eq_left (mem_range.1 y), Fin.sum_univ_succ]; simp, sum_add_distrib, sum_comm (s := range h)]
        simp only [m0, map_sub, map_sum, mul_sub, sum_sub_distrib, mul_sum]
        constructor <;> intro y <;> linear_combination y) fun o => .ret ?_
    · push Not at y
      obtain rfl : m = m0 := funext fun j => sub_eq_zero.1 ((map_eq_zero_iff _ (RingEquiv.injective _)).1 (congrFun y.1 j))
      rw [e]; linear_combination -y.2
    · dsimp only
      rw [sum_blk b _ fun o y => by simp [z o y]]
      refine iff_of_eq (congrArg (o.2 = · + r) (sum_congr rfl fun n y => ?_))
      simp only [mem_range.1 y, ite_true, dm y, ext_val, map_sum, map_mul, mul_sum, mul_assoc]
      simp only [add_comm _ n, pow_add, RingAut.mul_apply']
end Desc

/-- AND layer: product rounds (all coefficients but the middle one), then the tail of m clear values.
Returns (wy, wu, scale of the rider, v) -/
def prods (m : ℕ) : List (ℕ × ℕ) → K → Pt ((ℕ → K) × (ℕ → K) × K × K)
  | [], v => round (1 / q) (Fin m → K) (Fin m → K) inferInstance fun y r => ret (ext r, ext y, 1, v + ∑ i, r i * y i)
  | s :: t, v => round ((2 * s.1 : ℕ) / q) (Fin (2 * s.1) → K) K inferInstance fun c r =>
      (prods m t (r ^ s.1 * v + ∑ j : Fin (2 * s.1), r ^ (if j.1 < s.1 then j.1 else j.1 + 1) * c j)).bind fun o =>
      ret (fun n => r ^ (n / s.2) * o.1 (n % s.2), fun n => r ^ (s.1 - n / s.2) * o.2.1 (n % s.2), o.2.2.1 * r ^ s.1, o.2.2.2)
lemma lab_prods {L m} (h : 1 / q ∈ L) : ∀ l (v : K), (∀ s ∈ l, ((2 * s.1 : ℕ) : ℚ) / q ∈ L) → LabS L (prods m l v)
  | [], _, _ => .round h fun _ _ => .ret
  | s :: t, _, k => .round (k s (by simp)) fun _ _ => (lab_prods h t _ fun b y => k b (by simp [y])).bind fun _ => .ret
theorem prods_rd (m : ℕ) : ∀ l T (v ρ : K) (Y U : ℕ → K), Steps m T l → (∀ o, T ≤ o → Y o = 0 ∧ U o = 0) →
    Rd1 (prods m l v) (v = ∑ i ∈ range T, Y i * U i + ρ)
      fun o => o.2.2.2 = ∑ i ∈ range T, (o.1 i * Y i + o.2.1 i * U i) + o.2.2.1 * ρ
  | [], _, v, ρ, Y, U, rfl, _ => by
    classical
    refine .round (fun y r => ∑ i, r i * (y i - Y i) = ∑ i, y i * U i + ρ - v) (fun k y => Pr_aff (by_contra fun b => k ?_))
      (fun k => ⟨fun i => Y i, fun r => by simp [k, Finset.sum_range]⟩) fun y r => .ret ?_
    · push Not at b
      obtain rfl : y = fun i : Fin _ => Y i := funext fun i => sub_eq_zero.1 (congrFun b.1 i)
      rw [Finset.sum_range]; linear_combination -b.2
    · simp only [Finset.sum_range, ext_val, mul_sub, sum_sub_distrib, sum_add_distrib]
      constructor <;> intro y <;> linear_combination y
  | (a, h) :: t, T, v, ρ, Y, U, ⟨b, c⟩, z => by
    let g : K[X] := ∑ o ∈ range h, ∑ i : Fin (a + 1), ∑ j : Fin (a + 1), monomial (i + (a - j)) (Y (i * h + o) * U (j * h + o))
    have g1 : g.natDegree < 2 * a + 1 := Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun _ _ =>
      natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_sum_le_of_forall_le _ _ fun _ _ =>
      (natDegree_monomial_le _).trans (by omega))
    have g2 : g.coeff a = ∑ i ∈ range T, Y i * U i := by
      rw [sum_blk b _ fun o y => by simp [z o y]]
      simp only [g, finsetSum_coeff, coeff_monomial]
      refine sum_congr rfl fun o _ => sum_congr rfl fun i _ => ?_
      rw [sum_eq_single i (fun j _ n => ite_eq_right (by omega)) (by simp), ite_eq_left (by omega)]
    let p : Fin (2 * a + 1) := ⟨a, by omega⟩
    have sa : ∀ j : Fin (2 * a), (p.succAbove j : ℕ) = if j.1 < a then j.1 else j.1 + 1 := fun j => by
      simp only [Fin.succAbove, Fin.lt_def, p]; split_ifs <;> simp_all
    refine .round (fun c r => ∑ j : Fin (2 * a + 1), r ^ (j : ℕ) * (p.insertNth (v - ρ) c : Fin _ → K) j = ∑ j : Fin (2 * a + 1), r ^ (j : ℕ) * g.coeff j)
      (fun k c => Pr_powers fun y => k ?_) (fun k => ⟨fun j => g.coeff (p.succAbove j), fun r => ?_⟩) fun c' r => .bind (by
        convert prods_rd m t h _ (r ^ a * ρ) (fun o => if o < h then ∑ i : Fin (a + 1), r ^ (i : ℕ) * Y (i * h + o) else 0)
          (fun o => if o < h then ∑ i : Fin (a + 1), r ^ (a - i) * U (i * h + o) else 0) c
          fun o y => ⟨ite_eq_right (by omega), ite_eq_right (by omega)⟩ using 1
        have : ∑ j : Fin (2 * a + 1), r ^ (j : ℕ) * g.coeff j = g.eval r := by
          rw [eval_eq_sum_range' g1, Finset.sum_range]; simp [mul_comm]
        rw [this, Fin.sum_univ_succAbove _ p, sum_congr (s₁ := range h) (g := fun o => ∑ i : Fin (a + 1), ∑ j : Fin (a + 1),
          Y (i * h + o) * U (j * h + o) * r ^ (i + (a - j))) rfl fun o y => by
            simp only [mem_range.1 y, ite_true, sum_mul_sum]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring]
        simp only [g, eval_finsetSum, eval_monomial, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, sa, p]
        constructor <;> intro y <;> linear_combination y) fun o => .ret ?_
    · have := congrFun y p
      simp only [Fin.insertNth_apply_same, p, g2] at this
      linear_combination this
    · simp only [Fin.sum_univ_succAbove _ p, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      simp [p, g2, k]
    · dsimp only
      rw [sum_blk b _ fun o y => by simp [z o y], mul_assoc]
      refine iff_of_eq (congrArg (o.2.2.2 = · + _) (sum_congr rfl fun n y => ?_))
      simp only [mem_range.1 y, ite_true, dm y, mul_sum, sum_add_distrib]
      congr 1 <;> exact sum_congr rfl fun _ _ => by ring
end SampledLists.TerminalLayers
#print axioms SampledLists.TerminalLayers.digits_rd
#print axioms SampledLists.TerminalLayers.digits_alive
#print axioms SampledLists.TerminalLayers.desc_rd
#print axioms SampledLists.TerminalLayers.prods_rd
