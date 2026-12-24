import TowerZeroKnowledge.MaskedTopProverRuns
/-! The free part of the view of the masked top is uniform. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
theorem folds_add (z : List K) (a b : ℕ → K) (c) : folds z (a + b) c = folds z a c + folds z b c := by simp only [folds_eq, Pi.add_apply, mul_add, sum_add_distrib]
theorem folds7 {z : List K} (l : z.length = 7) (a : ℕ → K) (c) : folds z a c = ∑ ρ ∈ range 128, eqT z ρ * a (ρ + 128 * c) := by rw [folds_eq, l]; rfl
namespace MkT
variable {P : Slot K} (Z : MkT K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (dL : S → ℕ → K × K) (x : S) (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (p0 : ℕ)
abbrev La := (Fin (Z.I1 N).length → K) × (Fin 2 → K)
abbrev Om := Z.La N × (Fin (128 * N.L0.c.k) → Fq) × (Fin N.L0.c.k → K)
variable (D : Z.La N → ℕ → K)
/-- the committed rows: the clients' table for the pads ω.1, plus uniform symbols on the mask columns -/
noncomputable def fO (ω : Z.Om N Fq) (i : ℕ) : K := D ω.1 i + if Mc (i / 128) ∨ Ac (i / 128) ∨ Rc (i / 128) then (ex0 ω.2.1 i : Fq) else 0
/-- what the load test of the program gives: calls and special slots read no pad; pads are free leaves; the row ra rb = rc at slot p0 -/
structure Bd : Prop where
  hon : ∀ α, Z.Hon N dX dL x (D α)
  mem : ∀ α i, D α i ∈ Fq ∧ (128 * N.L0.c.k ≤ i → D α i = 0)
  fix : ∀ α β, N.Y.WE Z.fi N.nJ (N.bits (D α)) (N.bits (D β)) ∧ ∀ J < 2 ^ (P.ln + Z.lb), P.pair (dX x) N.nJ (N.bits (D α)) Z.a Z.lb J = P.pair (dX x) N.nJ (N.bits (D β)) Z.a Z.lb J
  pad : ∀ α (j : Fin (Z.I1 N).length), pa P.n Z.sw (d1 (P := P) N dX x (D α)) (Z.I1 N)[j] = α.1 j
  rab : ∀ α δ, ∀ j < 2 ^ P.ln, ∀ i : Fin 2, ∀ q < 2 ^ P.n, P.val (P.env (dX x) N.nJ (N.bits (D (α + (0, δ)))) j) i q = P.val (P.env (dX x) N.nJ (N.bits (D α)) j) i q + if q = p0 then δ i else 0
abbrev Th (w : N.L0.Q) := ((((((Unit × (Fin (Z.I1 N).length → K)) × (Fin 2 → K)) × (Fin 32 → K) × K) × (Fin (Z.k4 + 14) → K)) × ({c : Fin N.L0.c.k // Ac c} → K)) ×
  (Fin 128 → ({a : Fin N.L0.c.n // a ∈ N.L0.ps w} → Fq) × (Fin N.L0.np → K))) × ({c : Fin N.L0.c.k // ¬ Ac c} → K)
variable {Z N dX dL x Fq Mc Ac Rc p0 D} {JR} (z : Z.TZ N Fq Mc Ac Rc JR p0) (B : Z.Bd N dX dL x Fq p0 D)
include B in
theorem fO_mem (ω i) : Z.fO N Fq Mc Ac Rc D ω i ∈ Fq := add_mem (B.mem _ _).1 (by split_ifs; exacts [Subtype.mem _, zero_mem _])
include z
theorem enc_mem {g : ℕ → K} (m : ∀ i, g i ∈ Fq) (a) : N.L0.c.enc a g ∈ Fq := sum_mem fun _ _ => mul_mem (m _) (z.tf.2.2.2.2 _ _)
theorem fO_env (ω) : P.env (dX x) N.nJ (N.bits (Z.fO N Fq Mc Ac Rc D ω)) = P.env (dX x) N.nJ (N.bits (D ω.1)) ∧ N.Y.WE Z.fi N.nJ (N.bits (Z.fO N Fq Mc Ac Rc D ω)) (N.bits (D ω.1)) :=
  env_eq z fun i n => by rw [fO, if_neg n]; simp
theorem fO_add (δ : ℕ → Fq) (s : ∀ i, δ i ≠ 0 → Mc (i / 128) ∨ Ac (i / 128) ∨ Rc (i / 128)) (ω) : Z.fO N Fq Mc Ac Rc D (ω + ((0, fun i => δ i, 0) : Z.Om N Fq)) = Z.fO N Fq Mc Ac Rc D ω + fun i => (δ i : K) := funext fun i => by
  simp only [fO, Pi.add_apply, Prod.fst_add, add_zero]; split_ifs with y
  · have := (z.cols _).1 y; simp [ex0, show i < 128 * N.L0.c.k by omega, add_assoc]
  · rw [show δ i = 0 by by_contra n; exact y (s i n)]; simp
theorem cd_eq {a : K} (m : a ∈ Fq) {β : ℕ → K} (b : ∀ c, Bit (β c)) (e : a = ∑ c ∈ range 32, N.TF c * β c) : ∀ c < 32, N.cd a c = β c := fun c l => by
  have k : ∀ β : ℕ → K, (∀ c, Bit (β c)) → ∑ i ∈ ({i | β i.1 = 1} : Finset (Fin 32)), N.TF i = ∑ c ∈ range 32, N.TF c * β c := fun β b => by
    rw [sum_filter, ← Fin.sum_univ_eq_sum_range fun c => N.TF c * β c]; exact sum_congr rfl fun i _ => by rcases b i with y | y <;> simp [y]
  have := Finset.ext_iff.mp (z.tf.1 ((k _ (z.tf.2.1 a)).trans (((z.tf.2.2.1 a m).symm.trans e).trans (k _ b).symm))) ⟨c, l⟩
  rcases z.tf.2.1 a c with x | x <;> rcases b c with y | y <;> simp_all
include B
theorem fO_hon (ω) : Z.Hon N dX dL x (Z.fO N Fq Mc Ac Rc D ω) := by
  have e := fO_env (dX := dX) (x := x) (D := D) z ω; have H := B.hon ω.1
  refine ⟨by simp only [Sys.low_eq (ni := Z.ni) e.2]; exact H.lay, ?_, by unfold d1; rw [e.1]; exact H.eq, fun i => z.tf.2.2.1 _ (fO_mem B ω i)⟩
  have := H.top; unfold Slot.Top Slot.pair at this ⊢; rwa [e.1]
noncomputable def uT (η : N.L0.H) (o : O2 K) (y : K) (w : N.L0.Q) (t1 : ℕ → K) (t2 : Z.Om N Fq → ℕ → K) (ω : Z.Om N Fq) : Z.Th N Fq Ac w := let f := Z.fO N Fq Mc Ac Rc D ω
  ((((((((), fun j => t1 j + ω.1.1 j), fun i => mle o.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f) o.1.2) i)), fun c => sW N.nJ o.2.1.2 (fun i => N.cd (f i)) c, ip N.L0.nv (folds o.2.2 o.2.1.1) (folds o.2.2 f)),
    fun i => t2 ω i + pa N.L0.nv Z.sq (ex0 ω.2.2) i), fun c => D2 f (ex0 ω.2.2) o.2.2 y c.1),
    fun ρ => (fun a => ⟨N.L0.c.enc a.1 fun I => f (ρ + 128 * I), enc_mem z (fun _ => fO_mem B _ _) _⟩, fun q => prw N η q fun c => f (ρ + 128 * c))), fun c => D2 f (ex0 ω.2.2) o.2.2 y c.1)
theorem uni {η o y w t1 t2} (g0 : eqT (o : O2 K).1.1 p0 ≠ 0) (l : o.1.1.length = P.n ∧ o.1.2.length = P.ln ∧ o.2.2.length = 7) (so : ∀ i, Mc (i / 128) ∨ Ac (i / 128) → o.2.1.1 i = 0 ∧ o.2.1.2 i = 0)
    (g2 : TTests Fq JR o) (gy : y ≠ 0 ∧ y ≠ 1) (g4 : T4' N Fq Mc η w)
    (ht : ∀ ω ω', ω.1 = ω'.1 → (∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → Z.fO N Fq Mc Ac Rc D ω i = Z.fO N Fq Mc Ac Rc D ω' i) → t2 ω = t2 ω') : Unif (uT z B η o y w t1 t2) := by
  have fe : ∀ ω, P.fenv (dX x) N.nJ (N.bits (Z.fO N Fq Mc Ac Rc D ω)) = P.fenv (dX x) N.nJ (N.bits (D ω.1)) := fun ω => by unfold Slot.fenv; rw [(fO_env z ω).1]
  have fp : ∀ (ω : Z.Om N Fq) e, Z.fO N Fq Mc Ac Rc D (ω + (0, 0, e)) = Z.fO N Fq Mc Ac Rc D ω ∧ t2 (ω + (0, 0, e)) = t2 ω ∧ ∀ c, ex0 (ω + (0, 0, e)).2.2 c = ex0 ω.2.2 c + ex0 e c := fun ω e => by
    have : Z.fO N Fq Mc Ac Rc D (ω + (0, 0, e)) = Z.fO N Fq Mc Ac Rc D ω := funext fun i => by simp [fO]
    exact ⟨this, ht _ _ (by simp) fun _ _ => by rw [this], fun c => by unfold ex0; split_ifs <;> simp⟩
  have sk : ∀ i : Fin (Z.k4 + 14), Z.sq i < N.L0.c.k ∧ Z.sq i < 2 ^ N.L0.nv := fun i => by have := (z.cols _).1 (.inr (.inl (z.sq i i.2).1)); have := z.k.2.2.1; omega
  have lo : ∀ (δ : ℕ → Fq) (s : ∀ i, δ i ≠ 0 → Mc (i / 128) ∨ Ac (i / 128)) ω, (uT z B η o y w t1 t2 (ω + ((0, fun i => δ i, 0) : Z.Om N Fq))).1.1.1 = (uT z B η o y w t1 t2 ω).1.1.1 := fun δ s ω => by
    have e : ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → Z.fO N Fq Mc Ac Rc D (ω + ((0, fun i => δ i, 0) : Z.Om N Fq)) i = Z.fO N Fq Mc Ac Rc D ω i := fun i n => by
      rw [fO_add z δ fun i k => (s i k).imp_right .inl, Pi.add_apply, show δ i = 0 by by_contra k; exact n (s i k)]; simp
    simp only [uT, fe, ht _ _ (by simp) e, fold_col (C := fun c => Mc c ∨ Ac c) (fun i k => (so i k).1) e _ l.2.2.le, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk.injEq, true_and, and_true]
    funext c; unfold sW ip
    exact sum_congr rfl fun i _ => by by_cases k : Mc (i / 128) ∨ Ac (i / 128); exacts [by rw [(so i k).2, zero_mul, zero_mul], by beta_reduce; rw [e i k]]
  have d2 : ∀ (f δ p : ℕ → K) c, D2 (f + δ) p o.2.2 y c = D2 f p o.2.2 y c + (1 - y) * ∑ ρ ∈ range 128, eqT o.2.2 ρ * δ (ρ + 128 * c) := fun f δ p c => by simp only [D2, folds_add, folds7 l.2.2 δ]; ring
  refine Unif.add (ψ := fun ω => (uT z B η o y w t1 t2 ω).1) (Unif.add (ψ := fun ω => (uT z B η o y w t1 t2 ω).1.1) (Unif.add (ψ := fun ω => (uT z B η o y w t1 t2 ω).1.1.1)
    (Unif.add (ψ := fun ω => (uT z B η o y w t1 t2 ω).1.1.1.1) (Unif.add (ψ := fun ω => (uT z B η o y w t1 t2 ω).1.1.1.1.1) (Unif.add (ψ := fun ω => (uT z B η o y w t1 t2 ω).1.1.1.1.1.1)
    (Unif.add Unif.unit _ fun d => ⟨((d, 0), 0), fun ω => ⟨rfl, funext fun j => by simp [add_assoc]⟩⟩) _ fun d => ⟨((0, fun i => d i / eqT o.1.1 p0), 0), fun ω => ⟨by simp [uT], funext fun i => ?_⟩⟩) _ fun d => ?_) _ fun d =>
    ⟨(0, 0, fun c => ∑ i, pt1 (Z.sq i.1) (d i) c), fun ω => ⟨by simp [uT, fp], funext fun i => ?_⟩⟩) _ fun d => ?_) _ fun d => ?_) _ fun d =>
    ⟨(0, 0, fun c => if a : Ac c then 0 else d ⟨c, a⟩ / y), fun ω => ⟨?_, funext fun c => by simp only [fp, D2, Pi.add_apply]; simp only [ex0, dif_pos c.1.2, dif_neg c.2]; linear_combination mul_div_cancel₀ (d c) gy.1⟩⟩
  · have o1 := sum_eq1 o.1.2
    simp only [fe, Pi.add_apply, Prod.fst_add, mle_eq o.1.1, ip, l.1, ← Slot.val_mle, mle_eq o.1.2, l.2.1] at o1 ⊢
    rw [sum_congr rfl fun q m => by rw [sum_congr rfl fun j k => by rw [B.rab _ _ j (mem_range.mp k) i q (mem_range.mp m), mul_add], sum_add_distrib, ← sum_mul, o1, one_mul, mul_add], sum_add_distrib]
    simp [z.k.2.2.2.2.2, mul_div_cancel₀ _ g0]
  · have t0 : N.TF 0 ≠ 0 := fun e => by simpa using z.tf.1 (a₁ := {0}) (a₂ := ∅) (by simpa using e)
    choose T sT e1 e2 using fun c => g2.1 (ex0 d.1 c) (if c = 0 then d.2 / N.TF 0 else 0)
    have lt : ∀ c, ∀ i ∈ T c, i < 2 ^ (6 + N.nJ) := fun c i m => by have := (z.cols _).1 (.inr (.inr (z.jr i (sT c m)))); have := z.k.2.2.1; rw [← z.k.2.2.2.1, pow_add]; omega
    have sm : ∀ c (g : ℕ → K), ∑ i ∈ range (2 ^ (6 + N.nJ)), g i * (if i ∈ T c then 1 else 0) = ∑ i ∈ T c, g i := fun c g => by
      simp only [mul_ite, mul_one, mul_zero, ← sum_filter]; exact sum_congr (by ext i; simpa using lt c i) fun _ _ => rfl
    let δ : ℕ → Fq := fun i => ⟨∑ c ∈ range 32, N.TF c * if i ∈ T c then 1 else 0, sum_mem fun c m => mul_mem (z.tf.2.2.2.1 c (mem_range.mp m)) (by split_ifs; exacts [one_mem _, zero_mem _])⟩
    refine ⟨(0, fun i => δ i, 0), fun ω => ⟨by simp [uT, fe], ?_⟩⟩
    rw [fO_add z δ fun i n => by
      obtain ⟨c, -, y⟩ := exists_ne_zero_of_sum_ne_zero (s := range 32) (f := fun c => N.TF c * if i ∈ T c then 1 else 0) fun e => n (Subtype.ext e); exact .inr (.inr (z.jr i (sT c (by by_contra k; simp [k] at y))))]
    refine Prod.ext (funext fun c => ?_) ?_
    · have := fun i => cd_eq z (add_mem (fO_mem (Mc := Mc) (Ac := Ac) (Rc := Rc) B ω i) (δ i).2) (β := fun c => N.cd (Z.fO N Fq Mc Ac Rc D ω i) c + if i ∈ T c then 1 else 0)
        (fun c => by rcases z.tf.2.1 (Z.fO N Fq Mc Ac Rc D ω i) c with y | y <;> split_ifs <;> simp [y, Bit, CharTwo.add_self_eq_zero])
        (by simp only [mul_add, sum_add_distrib, ← z.tf.2.2.1 _ (fO_mem B ω i), δ]) c c.2
      simp only [sW, ip, Pi.add_apply, Prod.fst_add, this, mul_add, sum_add_distrib, sm, e1, ex0, dif_pos c.2]
    · simp only [ip, folds_add, mul_add, sum_add_distrib, Prod.snd_add, add_right_inj, folds7 l.2.2 fun i => (δ i : K), mul_sum]
      have := sum_split 128 (2 ^ N.L0.nv) fun i => folds o.2.2 o.2.1.1 (i / 128) * eqT o.2.2 (i % 128) * δ i
      rw [show 128 * 2 ^ N.L0.nv = 2 ^ (6 + N.nJ) by rw [← z.k.2.2.2.1, pow_add]; rfl] at this
      refine Eq.trans (sum_congr rfl fun c _ => sum_congr rfl fun ρ m => by
        have := mem_range.mp m; rw [show (ρ + 128 * c) / 128 = c by omega, show (ρ + 128 * c) % 128 = ρ by omega, mul_assoc]) (this.symm.trans ?_)
      simp only [δ, mul_sum, mul_left_comm _ (N.TF _)]; rw [sum_comm]
      simp only [← mul_sum, sm, e2]; simp [mul_div_cancel₀ _ t0]
  · simp only [fp, pa, trunc, if_pos (sk i).2, Pi.add_apply, add_assoc, add_right_inj]
    rw [ex0, dif_pos (sk i).1]
    exact (sum_eq_single i (fun j _ n => if_neg fun y => n (Fin.ext ((z.sq i i.2).2 j j.2 y.symm))) (by simp)).trans (if_pos rfl)
  · choose e he using fun c => g2.2 (d c / (1 - y))
    let δ : ℕ → Fq := fun i => if a : Ac (i / 128) then e ⟨⟨i / 128, (z.cols _).1 (.inr (.inl a))⟩, a⟩ (i % 128) else 0
    have s : ∀ i, δ i ≠ 0 → Ac (i / 128) := fun i n => by by_contra a; exact n (dif_neg a)
    refine ⟨(0, fun i => δ i, 0), fun ω => ⟨lo δ (fun i n => .inr (s i n)) ω, funext fun c => ?_⟩⟩
    simp only [fO_add z δ fun i n => .inr (.inl (s i n)), d2, Prod.snd_add, add_zero, Pi.add_apply, add_right_inj]
    rw [sum_congr rfl (g := fun ρ => eqT o.2.2 ρ * e c ρ) fun ρ m => ?_, he, mul_div_cancel₀ _ (sub_ne_zero.mpr gy.2.symm)]
    have := mem_range.mp m
    simp only [δ, show (ρ + 128 * c.1.1) / 128 = c.1.1 by omega, show (ρ + 128 * c.1.1) % 128 = ρ by omega, dif_pos c.2]
  · choose g sg e1 e2 using fun ρ => g4 (fun a => if k : ∃ b : {a : Fin N.L0.c.n // a ∈ N.L0.ps w}, b.1.1 = a then (d ρ).1 k.choose else 0) (ex0 (d ρ).2)
    let δ : ℕ → Fq := fun i => g ⟨i % 128, Nat.mod_lt _ (by omega)⟩ (i / 128)
    have dr : ∀ (ρ : Fin 128) I, δ (ρ + 128 * I) = g ρ I := fun ρ I => by simp only [δ, show (ρ.1 + 128 * I) / 128 = I by omega, show (ρ.1 + 128 * I) % 128 = ρ by omega]
    refine ⟨(0, fun i => δ i, 0), fun ω => ⟨Prod.ext (lo δ (fun i n => .inl (sg _ _ n)) ω) (funext fun c => ?_), funext fun ρ => Prod.ext (funext fun a => Subtype.ext ?_) (funext fun q => ?_)⟩⟩
    all_goals simp only [uT, fO_add z δ fun i n => .inl (sg _ _ n), d2, Prod.snd_add, Prod.fst_add, add_zero, Pi.add_apply, dr, Subfield.coe_add]
    · rw [sum_eq_zero fun ρ m => ?_, mul_zero, add_zero]
      rw [dr ⟨ρ, mem_range.mp m⟩, show g _ _ = 0 by by_contra n; exact (z.cols _).2 ⟨sg _ _ n, c.2⟩]; simp
    · have k : ∃ b : {a : Fin N.L0.c.n // a ∈ N.L0.ps w}, b.1.1 = a.1.1 := ⟨a, rfl⟩
      have := e1 ρ a.1 a.2; rw [dif_pos k, show k.choose = a from Subtype.ext (Fin.ext k.choose_spec)] at this
      simp only [← this, Code.enc, add_mul, sum_add_distrib]
    · have := e2 ρ q q.2; rw [ex0, dif_pos q.2] at this
      simp only [← this, prw, mle, mle_add]
  · simp only [uT, fp, Prod.fst_add, add_zero, Prod.mk.injEq, true_and, and_true, D2, pa, trunc]
    exact ⟨funext fun i => by simp [ex0, sk i, (z.sq i i.2).1], funext fun c => by simp [ex0, c.2]⟩
end MkT
end TowerProofs
