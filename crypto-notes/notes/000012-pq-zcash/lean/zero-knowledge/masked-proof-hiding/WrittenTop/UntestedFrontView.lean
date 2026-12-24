import WrittenTop.TopOracleProtocol
/-! The view statements again, for the untested front and a list of points. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
namespace MkG
section
variable {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))) (Rel : S → (ℕ → T2 K) → Prop) (Y : Pre K Cell) (x : S) (enc : List K → Msg) (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (JR : Finset ℕ) (p0 : ℕ)
  (η : N.L0.H) (f p : ℕ → K)
structure RunU (cs : ℕ → Cell) (X1 X2 : List (List (Tg K))) (o1 : O1 K) (b1 : B1 K P.n) (o2 : O2 K) (F : Val K) : Prop where
  a : play (fx cs) (Z.q1 N dX Y x (N.bits f)) [[], []] = some ([[], []] ++ X1, o1)
  b : play (fx cs) (join enc ((Z.q1 N dX Y x (N.bits f)).map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) (Z.V1 N pre x)) [[], []] = some ([[], []] ++ X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))), o1, b1)
  c : play (fx cs) (Z.q2 N dX Y x (fun _ => True) f (slp N η (PR N η f p)) o1 fun be => cf (Z.FF b1 be).1) ([[], []] ++ X1) = some ([[], []] ++ X1 ++ X2, o2)
  d : ∃ st, st.2.2.1 = F ∧ play (fx cs) (Z.JJoinU N dX pre Y x enc η f p) [[], []] = some ([[], []] ++ (X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) ++ X2.map (·.map (ap (pa N.L0.nv Z.sq p)))), o2, st)
variable {Z N dX pre Rel Y x enc Fq Mc Ac Rc JR p0 η f p} {f' p' : ℕ → K}
variable (z : Z.TZ N Y Fq Mc Ac Rc JR p0)
include z
variable {ε : ℝ} (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (H : ∀ g U, AL enc g (Y.q U) (pre x)) {cs : ℕ → Cell}
include h hd H
theorem run_mkU {X1 o1} (a : play (fx cs) (Z.q1 N dX Y x (N.bits f)) [[], []] = some ([[], []] ++ X1, o1)) : ∃ b1, ∀ η p,
    (play (fx cs) (Z.q2 N dX Y x (fun _ => True) f (slp N η (PR N η f p)) o1 fun be => cf (Z.FF b1 be).1) ([[], []] ++ X1) = none → play (fx cs) (Z.JJoinU N dX pre Y x enc η f p) [[], []] = none) ∧
    ∀ X2 o2, play (fx cs) (Z.q2 N dX Y x (fun _ => True) f (slp N η (PR N η f p)) o1 fun be => cf (Z.FF b1 be).1) ([[], []] ++ X1) = some ([[], []] ++ X1 ++ X2, o2) → ∃ F, Z.RunU N dX pre Y x enc η f p cs X1 X2 o1 b1 o2 F := by
  have j := ((q1_al (Z := Z) (N := N) (dX := dX) (W := N.bits f) (g := ap (pa P.n Z.sw (d1 (P := P) N dX x f))) H h.2.rl).map.join.2 (fx cs) [[], []]).1
  rw [play_map cs _ _ [[], []] _ (by rfl), a, Option.map_some, Option.map_eq_some_iff] at j
  obtain ⟨⟨_, _, b1⟩, j, e⟩ := j
  cases e
  refine ⟨b1, fun η p => ?_⟩
  have k := (P0_al (Z := Z) (N := N) (dX := dX) (f := f) (T0 := (fun _ => True)) (p := p) (sl := slp N η (PR N η f p)) H h.2.rl z.k.2.2.2.2.1
    ⟨N.L0.eta η, N.dK (enc (pinm N η (PR N η f p))), sh N.L0.np (N.dK (enc (pinm N η (PR N η f p))))⟩).join.2 (fx cs) [[], []]
  rw [← JJoinU, P0, play_bind, j, Option.bind_some, play_map cs _ _ ([[], []] ++ X1) _ (by simp)] at k
  refine ⟨fun c => by rw [c] at k; simpa using k.1, fun X2 o2 c => ?_⟩
  rw [c, Option.map_some, Option.map_eq_some_iff] at k
  obtain ⟨⟨⟨_, _, st⟩, d, e⟩, k⟩ := k
  cases e
  exact ⟨_, a, j, c, ⟨st, rfl, by simpa using d⟩⟩
theorem run_exU (n : play (fx cs) (Z.JJoinU N dX pre Y x enc η f p) [[], []] ≠ none) : ∃ X1 X2 o1 b1 o2 F, Z.RunU N dX pre Y x enc η f p cs X1 X2 o1 b1 o2 F := by
  cases a : play (fx cs) (Z.q1 N dX Y x (N.bits f)) [[], []] with
  | none =>
    have j := ((q1_al (Z := Z) (N := N) (dX := dX) (W := N.bits f) (g := ap (pa P.n Z.sw (d1 (P := P) N dX x f))) H h.2.rl).map.join.2 (fx cs) [[], []]).1
    have k := ((P0_al (Z := Z) (N := N) (dX := dX) (f := f) (T0 := (fun _ => True)) (p := p) (sl := slp N η (PR N η f p)) H h.2.rl z.k.2.2.2.2.1
      ⟨N.L0.eta η, N.dK (enc (pinm N η (PR N η f p))), sh N.L0.np (N.dK (enc (pinm N η (PR N η f p))))⟩).join.2 (fx cs) [[], []]).1
    rw [play_map cs _ _ [[], []] _ (by rfl), a, Option.map_none, Option.map_eq_none_iff] at j
    rw [← JJoinU, P0, play_bind, j, Option.bind_none, Option.map_eq_none_iff] at k; exact (n k).elim
  | some o =>
    obtain ⟨X1, e⟩ := play_pre _ _ _ _ a
    obtain ⟨b1, k⟩ := run_mkU z h hd H (X1 := X1) (o1 := o.2) (by rw [a, e])
    obtain ⟨u, c⟩ := Option.ne_none_iff_exists'.mp (mt (k η p).1 n)
    obtain ⟨X2, e'⟩ := play_pre _ _ _ _ c
    obtain ⟨F, r⟩ := (k η p).2 X2 u.2 (by rw [c, e'])
    exact ⟨_, _, _, _, _, F, r⟩
theorem run_syncU {X1 X2 o1 b1 o2 F} (r : Z.RunU N dX pre Y x enc η f' p' cs X1 X2 o1 b1 o2 F) (p) : ∃ Y1 Y2 b F', Z.RunU N dX pre Y x enc η f p cs Y1 Y2 o1 b o2 F' := by
  rcases q1_sy h.2 (W := N.bits f) cs [[], []] _ rfl with y | ⟨Y1, _, _, _, a, a', l, _, ⟨rfl, so⟩, -⟩
  · cases r.a.symm.trans y.2
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.a.symm.trans a'))); cases r.a.symm.trans a'
  obtain ⟨b, k⟩ := run_mkU z h hd H a
  rcases q2_sy z so cs ([[], []] ++ Y1) ([[], []] ++ X1) (by simp [l]) with y | ⟨Y2, _, _, _, c, c', _, _, ⟨rfl, -⟩, -⟩
  · cases r.c.symm.trans y.2
  cases congrArg (·.2) (Option.some.inj (r.c.symm.trans c'))
  obtain ⟨F', r'⟩ := (k η p).2 _ _ c
  exact ⟨_, _, _, _, r'⟩
omit H in
theorem run_eU (H : Z.Hon N dX Rel Y x f) {X1 X2 o1 b1 o2 F} (r : Z.RunU N dX pre Y x enc η f p cs X1 X2 o1 b1 o2 F) :
    F 0 = ip N.L0.nv (folds o2.2.2 o2.2.1.1) (folds o2.2.2 f) + ip N.L0.nv (cf F) p := by
  obtain ⟨st, rfl, d⟩ := r.d
  exact (((P0_fq h hd z.tf.2.1 H z.k.2.2.2.2.1 z.k.2.2.2.1 _).join.2 (fx cs) [[], []]).2 _ d).2.2
end
section
variable {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (Rel : S → (ℕ → T2 K) → Prop) (Y : Pre K Cell) (x : S) (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (p0 : ℕ)
variable (D : Z.La N Y → ℕ → K)
abbrev ThU (w : List (Fin N.L0.c.n)) := ((((((Unit × (Fin (Z.I1 N Y).length → K)) × (Fin 2 → K)) × (Fin 32 → K) × K) × (Fin (Z.k4 + 14) → K)) × ({c : Fin N.L0.c.k // Ac c} → K)) ×
  (Fin 128 → ({a : Fin N.L0.c.n // a ∈ w} → Fq) × (Fin N.L0.np → K))) × ({c : Fin N.L0.c.k // ¬ Ac c} → K)
variable {Z N dX Rel Y x Fq Mc Ac Rc p0 D} {JR} (z : Z.TZ N Y Fq Mc Ac Rc JR p0) (B : Z.BdA N dX Y x Fq p0 D)
include z
include B
noncomputable def uTU (η : N.L0.H) (o : O2 K) (y : K) (w : List (Fin N.L0.c.n)) (t1 : ℕ → K) (t2 : Z.Om N Y Fq → ℕ → K) (ω : Z.Om N Y Fq) : Z.ThU N Y Fq Ac w := let f := Z.fO N Y Fq Mc Ac Rc D ω
  ((((((((), fun j => t1 j + ω.1.1 j), fun i => mle o.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f) o.1.2) i)), fun c => sW N.nJ o.2.1.2 (fun i => N.cd (f i)) c, ip N.L0.nv (folds o.2.2 o.2.1.1) (folds o.2.2 f)),
    fun i => t2 ω i + pa N.L0.nv Z.sq (ex0 ω.2.2) i), fun c => D2 f (ex0 ω.2.2) o.2.2 y c.1),
    fun ρ => (fun a => ⟨N.L0.c.enc a.1 fun I => f (ρ + 128 * I), enc_mem z (fun _ => fO_memA B _ _) _⟩, fun q => prw N η q fun c => f (ρ + 128 * c))), fun c => D2 f (ex0 ω.2.2) o.2.2 y c.1)
theorem uniU {η o y w t1 t2} (g0 : eqT (o : O2 K).1.1 p0 ≠ 0) (l : o.1.1.length = P.n ∧ o.1.2.length = P.ln ∧ o.2.2.length = 7) (so : ∀ i, Mc (i / 128) ∨ Ac (i / 128) → o.2.1.1 i = 0 ∧ o.2.1.2 i = 0)
    (g2 : TTests Fq JR o) (gy : y ≠ 0 ∧ y ≠ 1) (g4 : T4L N Fq Mc η w)
    (ht : ∀ ω ω', ω.1 = ω'.1 → (∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → Z.fO N Y Fq Mc Ac Rc D ω i = Z.fO N Y Fq Mc Ac Rc D ω' i) → t2 ω = t2 ω') : Unif (uTU z B η o y w t1 t2) := by
  have fe : ∀ ω, P.fenv (dX x) N.nJ (N.bits (Z.fO N Y Fq Mc Ac Rc D ω)) = P.fenv (dX x) N.nJ (N.bits (D ω.1)) := fun ω => by unfold Slot.fenv; rw [(fO_env z ω).1]
  have fp : ∀ (ω : Z.Om N Y Fq) e, Z.fO N Y Fq Mc Ac Rc D (ω + (0, 0, e)) = Z.fO N Y Fq Mc Ac Rc D ω ∧ t2 (ω + (0, 0, e)) = t2 ω ∧ ∀ c, ex0 (ω + (0, 0, e)).2.2 c = ex0 ω.2.2 c + ex0 e c := fun ω e => by
    have : Z.fO N Y Fq Mc Ac Rc D (ω + (0, 0, e)) = Z.fO N Y Fq Mc Ac Rc D ω := funext fun i => by simp [fO]
    exact ⟨this, ht _ _ (by simp) fun _ _ => by rw [this], fun c => by unfold ex0; split_ifs <;> simp⟩
  have sk : ∀ i : Fin (Z.k4 + 14), Z.sq i < N.L0.c.k ∧ Z.sq i < 2 ^ N.L0.nv := fun i => by have := (z.cols _).1 (.inr (.inl (z.sq i i.2).1)); have := z.k.2.2.1; omega
  have lo : ∀ (δ : ℕ → Fq) (s : ∀ i, δ i ≠ 0 → Mc (i / 128) ∨ Ac (i / 128)) ω, (uTU z B η o y w t1 t2 (ω + ((0, fun i => δ i, 0) : Z.Om N Y Fq))).1.1.1 = (uTU z B η o y w t1 t2 ω).1.1.1 := fun δ s ω => by
    have e : ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → Z.fO N Y Fq Mc Ac Rc D (ω + ((0, fun i => δ i, 0) : Z.Om N Y Fq)) i = Z.fO N Y Fq Mc Ac Rc D ω i := fun i n => by
      rw [fO_add z δ fun i k => (s i k).imp_right .inl, Pi.add_apply, show δ i = 0 by by_contra k; exact n (s i k)]; simp
    simp only [uTU, fe, ht _ _ (by simp) e, fold_col (C := fun c => Mc c ∨ Ac c) (fun i k => (so i k).1) e _ l.2.2.le, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk.injEq, true_and, and_true]
    funext c; unfold sW ip
    exact sum_congr rfl fun i _ => by by_cases k : Mc (i / 128) ∨ Ac (i / 128); exacts [by rw [(so i k).2, zero_mul, zero_mul], by beta_reduce; rw [e i k]]
  have d2 : ∀ (f δ p : ℕ → K) c, D2 (f + δ) p o.2.2 y c = D2 f p o.2.2 y c + (1 - y) * ∑ ρ ∈ range 128, eqT o.2.2 ρ * δ (ρ + 128 * c) := fun f δ p c => by simp only [D2, folds_add, folds7 l.2.2 δ]; ring
  refine Unif.add (ψ := fun ω => (uTU z B η o y w t1 t2 ω).1) (Unif.add (ψ := fun ω => (uTU z B η o y w t1 t2 ω).1.1) (Unif.add (ψ := fun ω => (uTU z B η o y w t1 t2 ω).1.1.1)
    (Unif.add (ψ := fun ω => (uTU z B η o y w t1 t2 ω).1.1.1.1) (Unif.add (ψ := fun ω => (uTU z B η o y w t1 t2 ω).1.1.1.1.1) (Unif.add (ψ := fun ω => (uTU z B η o y w t1 t2 ω).1.1.1.1.1.1)
    (Unif.add Unif.unit _ fun d => ⟨((d, 0), 0), fun ω => ⟨rfl, funext fun j => by simp [add_assoc]⟩⟩) _ fun d => ⟨((0, fun i => d i / eqT o.1.1 p0), 0), fun ω => ⟨by simp [uTU], funext fun i => ?_⟩⟩) _ fun d => ?_) _ fun d =>
    ⟨(0, 0, fun c => ∑ i, pt1 (Z.sq i.1) (d i) c), fun ω => ⟨by simp [uTU, fp], funext fun i => ?_⟩⟩) _ fun d => ?_) _ fun d => ?_) _ fun d =>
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
    refine ⟨(0, fun i => δ i, 0), fun ω => ⟨by simp [uTU, fe], ?_⟩⟩
    rw [fO_add z δ fun i n => by
      obtain ⟨c, -, y⟩ := exists_ne_zero_of_sum_ne_zero (s := range 32) (f := fun c => N.TF c * if i ∈ T c then 1 else 0) fun e => n (Subtype.ext e); exact .inr (.inr (z.jr i (sT c (by by_contra k; simp [k] at y))))]
    refine Prod.ext (funext fun c => ?_) ?_
    · have := fun i => cd_eq z (add_mem (fO_memA (Mc := Mc) (Ac := Ac) (Rc := Rc) B ω i) (δ i).2) (β := fun c => N.cd (Z.fO N Y Fq Mc Ac Rc D ω i) c + if i ∈ T c then 1 else 0)
        (fun c => by rcases z.tf.2.1 (Z.fO N Y Fq Mc Ac Rc D ω i) c with y | y <;> split_ifs <;> simp [y, Bit, CharTwo.add_self_eq_zero])
        (by simp only [mul_add, sum_add_distrib, ← z.tf.2.2.1 _ (fO_memA B ω i), δ]) c c.2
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
  · choose g sg e1 e2 using fun ρ => g4.1 (fun a => if k : ∃ b : {a : Fin N.L0.c.n // a ∈ w}, b.1.1 = a then (d ρ).1 k.choose else 0) (ex0 (d ρ).2)
    let δ : ℕ → Fq := fun i => g ⟨i % 128, Nat.mod_lt _ (by omega)⟩ (i / 128)
    have dr : ∀ (ρ : Fin 128) I, δ (ρ + 128 * I) = g ρ I := fun ρ I => by simp only [δ, show (ρ.1 + 128 * I) / 128 = I by omega, show (ρ.1 + 128 * I) % 128 = ρ by omega]
    refine ⟨(0, fun i => δ i, 0), fun ω => ⟨Prod.ext (lo δ (fun i n => .inl (sg _ _ n)) ω) (funext fun c => ?_), funext fun ρ => Prod.ext (funext fun a => Subtype.ext ?_) (funext fun q => ?_)⟩⟩
    all_goals simp only [uTU, fO_add z δ fun i n => .inl (sg _ _ n), d2, Prod.snd_add, Prod.fst_add, add_zero, Pi.add_apply, dr, Subfield.coe_add]
    · rw [sum_eq_zero fun ρ m => ?_, mul_zero, add_zero]
      rw [dr ⟨ρ, mem_range.mp m⟩, show g _ _ = 0 by by_contra n; exact (z.cols _).2 ⟨sg _ _ n, c.2⟩]; simp
    · have k : ∃ b : {a : Fin N.L0.c.n // a ∈ w}, b.1.1 = a.1.1 := ⟨a, rfl⟩
      have := e1 ρ a.1 a.2; rw [dif_pos k, show k.choose = a from Subtype.ext (Fin.ext k.choose_spec)] at this
      simp only [← this, Code.enc, add_mul, sum_add_distrib]
    · have := e2 ρ q q.2; rw [ex0, dif_pos q.2] at this
      simp only [← this, prw, mle, mle_add]
  · simp only [uTU, fp, Prod.fst_add, add_zero, Prod.mk.injEq, true_and, and_true, D2, pa, trunc]
    exact ⟨funext fun i => by simp [ex0, sk i, (z.sq i i.2).1], funext fun c => by simp [ex0, c.2]⟩
end
variable {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))} {Rel : S → (ℕ → T2 K) → Prop} {Y : Pre K Cell} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {η : N.L0.H} {f p f' p' : ℕ → K} (z : Z.TZ N Y Fq Mc Ac Rc JR p0) {cs : ℕ → Cell} {X1 X2 W1 W2 o1 b1 b1' o2 F F'}
include z
theorem pairU (hy : Z.PreOK pre Rel Y x enc) (r : Z.RunU N dX pre Y x enc η f p cs X1 X2 o1 b1 o2 F) (r' : Z.RunU N dX pre Y x enc η f' p' cs W1 W2 o1 b1' o2 F') :
    (X1.map List.length = W1.map List.length ∧ TS (Z.I1 N Y) (N.Y.WE Z.fi N.nJ (N.bits f) (N.bits f') ∧ Y.E (fun j => P.val (P.env (dX x) N.nJ (N.bits f) j)) fun j => P.val (P.env (dX x) N.nJ (N.bits f') j)) True X1.flatten W1.flatten) ∧
    (o2.1.1.length = P.n ∧ o2.1.2.length = P.ln ∧ o2.2.2.length = 7 ∧ ∀ i, Mc (i / 128) ∨ Ac (i / 128) → o2.2.1.1 i = 0 ∧ o2.2.1.2 i = 0) ∧ X2.map List.length = W2.map List.length ∧
    TS (List.range' 0 (Z.k4 + 14)) (b1 = b1' ∧ ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → f i = f' i) ((∀ i < 2, mle o2.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f) o2.1.2) i) = mle o2.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f') o2.1.2) i)) ∧
      (∀ c < 32, sW N.nJ o2.2.1.2 (fun i => N.cd (f i)) c = sW N.nJ o2.2.1.2 (fun i => N.cd (f' i)) c) ∧ ∀ rs, ∀ q < N.L0.np, slp N η (PR N η f p) rs q = slp N η (PR N η f' p') rs q) X2.flatten W2.flatten := by
  rcases q1_sy (N := N) (dX := dX) hy (W := N.bits f) (W' := N.bits f') cs [[], []] [[], []] rfl with y | ⟨_, _, _, _, a, a', l, l', ⟨-, so⟩, t⟩
  · cases r.a.symm.trans y.1
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.a.symm.trans a))); cases r.a.symm.trans a
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r'.a.symm.trans a')))
  rcases q2_sy z so cs ([[], []] ++ X1) ([[], []] ++ W1) (by simp [l]) with y | ⟨_, _, _, _, c, c', _, k, ⟨-, u⟩, t'⟩
  · cases r.c.symm.trans y.1
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.c.symm.trans c))); cases r.c.symm.trans c
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r'.c.symm.trans c')))
  exact ⟨⟨l'.2, t⟩, u.2, k.2, t'.mono (fun e => ⟨by rw [e.1], e.2⟩) id⟩
end MkG
end TowerProofs
