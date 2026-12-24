import WrittenTop.FrontShape
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
namespace MkG
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
section
variable {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (Rel : S → (ℕ → T2 K) → Prop) (Y : Pre K Cell) (x : S) (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (p0 : ℕ)
variable (D : Z.La N Y → ℕ → K)
variable {Z N dX Rel Y x Fq Mc Ac Rc p0} {JR}
noncomputable def uE (a2 a3 : Prop) (η : N.L0.H) (o : O2 K) (t1 : ℕ → K) (t2 : Z.Om N Y Fq → ℕ → K) (ω : Z.Om N Y Fq) := let f := Z.fO N Y Fq Mc Ac Rc D ω
  (((((((), fun j : Fin (Z.I1 N Y).length => t1 j + ω.1.1 j), fun i : {_i : Fin 2 // a2} => mle o.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f) o.1.2) i.1)), fun c : {_c : Fin 32 // a3} => sW N.nJ o.2.1.2 (fun i => N.cd (f i)) c.1),
    fun i : Fin (Z.k4 + 14) => t2 ω i + pa N.L0.nv Z.sq (ex0 ω.2.2) i), fun (ρ : Fin 128) (q : Fin N.L0.np) => prw N η q fun c => f (ρ + 128 * c)), fun q : Fin N.L0.np => prw N η q (ex0 ω.2.2))
variable {D} (z : Z.TZ N Y Fq Mc Ac Rc JR p0) (B : Z.BdA N dX Y x Fq p0 D)
include z B
theorem uniE {a2 a3 η o t1 t2} (g0 : a2 → eqT (o : O2 K).1.1 p0 ≠ 0) (l : o.1.1.length = P.n ∧ o.1.2.length = P.ln ∧ o.2.2.length = 7) (so : ∀ i, Mc (i / 128) ∨ Ac (i / 128) → o.2.1.1 i = 0 ∧ o.2.1.2 i = 0)
    (g2 : a3 → TXs JR o) (g4 : T4L N Fq Mc η [])
    (ht : ∀ ω ω', ω.1 = ω'.1 → (∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → Z.fO N Y Fq Mc Ac Rc D ω i = Z.fO N Y Fq Mc Ac Rc D ω' i) → t2 ω = t2 ω') : Unif (uE (Z := Z) (N := N) (dX := dX) (x := x) (Mc := Mc) (Ac := Ac) (Rc := Rc) D a2 a3 η o t1 t2) := by
  have fe : ∀ ω, P.fenv (dX x) N.nJ (N.bits (Z.fO N Y Fq Mc Ac Rc D ω)) = P.fenv (dX x) N.nJ (N.bits (D ω.1)) := fun ω => by unfold Slot.fenv; rw [(fO_env z ω).1]
  have fp : ∀ (ω : Z.Om N Y Fq) e, Z.fO N Y Fq Mc Ac Rc D (ω + (0, 0, e)) = Z.fO N Y Fq Mc Ac Rc D ω ∧ t2 (ω + (0, 0, e)) = t2 ω ∧ ∀ c, ex0 (ω + (0, 0, e)).2.2 c = ex0 ω.2.2 c + ex0 e c := fun ω e => by
    have : Z.fO N Y Fq Mc Ac Rc D (ω + (0, 0, e)) = Z.fO N Y Fq Mc Ac Rc D ω := funext fun i => by simp [fO]
    exact ⟨this, ht _ _ (by simp) fun _ _ => by rw [this], fun c => by unfold ex0; split_ifs <;> simp⟩
  have sk : ∀ i : Fin (Z.k4 + 14), Z.sq i < N.L0.c.k ∧ Z.sq i < 2 ^ N.L0.nv := fun i => by have := (z.cols _).1 (.inr (.inl (z.sq i i.2).1)); have := z.k.2.2.1; omega
  have lo : ∀ (δ : ℕ → Fq) (s : ∀ i, δ i ≠ 0 → Mc (i / 128) ∨ Ac (i / 128)) ω, (uE (Z := Z) (N := N) (dX := dX) (x := x) (Mc := Mc) (Ac := Ac) (Rc := Rc) D a2 a3 η o t1 t2 (ω + ((0, fun i => δ i, 0) : Z.Om N Y Fq))).1.1 = (uE (Z := Z) (N := N) (dX := dX) (x := x) (Mc := Mc) (Ac := Ac) (Rc := Rc) D a2 a3 η o t1 t2 ω).1.1 := fun δ s ω => by
    have e : ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → Z.fO N Y Fq Mc Ac Rc D (ω + ((0, fun i => δ i, 0) : Z.Om N Y Fq)) i = Z.fO N Y Fq Mc Ac Rc D ω i := fun i n => by
      rw [fO_add z δ fun i k => (s i k).imp_right .inl, Pi.add_apply, show δ i = 0 by by_contra k; exact n (s i k)]; simp
    simp only [uE, fe, ht _ _ (by simp) e, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk.injEq, true_and, and_true]
    funext c; unfold sW ip
    exact sum_congr rfl fun i _ => by by_cases k : Mc (i / 128) ∨ Ac (i / 128); exacts [by rw [(so i k).2, zero_mul, zero_mul], by beta_reduce; rw [e i k]]
  refine Unif.add (ψ := fun ω => (uE (Z := Z) (N := N) (dX := dX) (x := x) (Mc := Mc) (Ac := Ac) (Rc := Rc) D a2 a3 η o t1 t2 ω).1) (Unif.add (ψ := fun ω => (uE (Z := Z) (N := N) (dX := dX) (x := x) (Mc := Mc) (Ac := Ac) (Rc := Rc) D a2 a3 η o t1 t2 ω).1.1) (Unif.add (ψ := fun ω => (uE (Z := Z) (N := N) (dX := dX) (x := x) (Mc := Mc) (Ac := Ac) (Rc := Rc) D a2 a3 η o t1 t2 ω).1.1.1)
    (Unif.add (ψ := fun ω => (uE (Z := Z) (N := N) (dX := dX) (x := x) (Mc := Mc) (Ac := Ac) (Rc := Rc) D a2 a3 η o t1 t2 ω).1.1.1.1) (Unif.add (ψ := fun ω => (uE (Z := Z) (N := N) (dX := dX) (x := x) (Mc := Mc) (Ac := Ac) (Rc := Rc) D a2 a3 η o t1 t2 ω).1.1.1.1.1)
    (Unif.add Unif.unit _ fun d => ⟨((d, 0), 0), fun ω => ⟨rfl, funext fun j => by simp [add_assoc]⟩⟩) _ fun d => ⟨((0, fun i => if a : a2 then d ⟨i, a⟩ / eqT o.1.1 p0 else 0), 0), fun ω => ⟨by simp [uE], funext fun ⟨i, a⟩ => ?_⟩⟩) _ fun d => ?_) _ fun d =>
    ⟨(0, 0, fun c => ∑ i, pt1 (Z.sq i.1) (d i) c), fun ω => ⟨by simp [uE, fp], funext fun i => ?_⟩⟩) _ fun d => ?_) _ fun d => ?_
  · have o1 := sum_eq1 o.1.2
    simp only [fe, Pi.add_apply, Prod.fst_add, mle_eq o.1.1, ip, l.1, ← Slot.val_mle, mle_eq o.1.2, l.2.1] at o1 ⊢
    rw [sum_congr rfl fun q m => by rw [sum_congr rfl fun j k => by rw [B.rab _ _ j (mem_range.mp k) i q (mem_range.mp m), mul_add], sum_add_distrib, ← sum_mul, o1, one_mul, mul_add], sum_add_distrib]
    simp [z.k.2.2.2.2.2, a, mul_div_cancel₀ _ (g0 a)]
  · by_cases a : a3; swap; exact ⟨0, fun ω => ⟨by rw [add_zero], funext fun c => (a c.2).elim⟩⟩
    choose T sT e1 using fun c => g2 a (ex0 (fun c => d ⟨c, a⟩) c)
    have lt : ∀ c, ∀ i ∈ T c, i < 2 ^ (6 + N.nJ) := fun c i m => by have := (z.cols _).1 (.inr (.inr (z.jr i (sT c m)))); have := z.k.2.2.1; rw [← z.k.2.2.2.1, pow_add]; omega
    have sm : ∀ c (g : ℕ → K), ∑ i ∈ range (2 ^ (6 + N.nJ)), g i * (if i ∈ T c then 1 else 0) = ∑ i ∈ T c, g i := fun c g => by
      simp only [mul_ite, mul_one, mul_zero, ← sum_filter]; exact sum_congr (by ext i; simpa using lt c i) fun _ _ => rfl
    let δ : ℕ → Fq := fun i => ⟨∑ c ∈ range 32, N.TF c * if i ∈ T c then 1 else 0, sum_mem fun c m => mul_mem (z.tf.2.2.2.1 c (mem_range.mp m)) (by split_ifs; exacts [one_mem _, zero_mem _])⟩
    refine ⟨(0, fun i => δ i, 0), fun ω => ⟨by simp [uE, fe], ?_⟩⟩
    rw [fO_add z δ fun i n => by
      obtain ⟨c, -, y⟩ := exists_ne_zero_of_sum_ne_zero (s := range 32) (f := fun c => N.TF c * if i ∈ T c then 1 else 0) fun e => n (Subtype.ext e); exact .inr (.inr (z.jr i (sT c (by by_contra k; simp [k] at y))))]
    refine funext fun ⟨c, _⟩ => ?_
    · have := fun i => cd_eq z (add_mem (fO_memA (Mc := Mc) (Ac := Ac) (Rc := Rc) B ω i) (δ i).2) (β := fun c => N.cd (Z.fO N Y Fq Mc Ac Rc D ω i) c + if i ∈ T c then 1 else 0)
        (fun c => by rcases z.tf.2.1 (Z.fO N Y Fq Mc Ac Rc D ω i) c with y | y <;> split_ifs <;> simp [y, Bit, CharTwo.add_self_eq_zero])
        (by simp only [mul_add, sum_add_distrib, ← z.tf.2.2.1 _ (fO_memA B ω i), δ]) c c.2
      simp only [sW, ip, Pi.add_apply, this, mul_add, sum_add_distrib, sm, e1, ex0, dif_pos c.2]
  · simp only [fp, pa, trunc, if_pos (sk i).2, Pi.add_apply, add_assoc, add_right_inj]
    rw [ex0, dif_pos (sk i).1]
    exact (sum_eq_single i (fun j _ n => if_neg fun y => n (Fin.ext ((z.sq i i.2).2 j j.2 y.symm))) (by simp)).trans (if_pos rfl)
  · choose g sg e1 e2 using fun ρ => g4.1 0 (ex0 (d ρ))
    let δ : ℕ → Fq := fun i => g ⟨i % 128, Nat.mod_lt _ (by omega)⟩ (i / 128)
    have dr : ∀ (ρ : Fin 128) I, δ (ρ + 128 * I) = g ρ I := fun ρ I => by simp only [δ, show (ρ.1 + 128 * I) / 128 = I by omega, show (ρ.1 + 128 * I) % 128 = ρ by omega]
    refine ⟨(0, fun i => δ i, 0), fun ω => ⟨lo δ (fun i n => .inl (sg _ _ n)) ω, funext fun ρ => funext fun q => ?_⟩⟩
    simp only [fO_add z δ fun i n => .inl (sg _ _ n), Pi.add_apply, dr]
    have := e2 ρ q q.2; rw [ex0, dif_pos q.2] at this
    simp only [← this, prw, mle, mle_add]
  · obtain ⟨g, sg, -, e2⟩ := g4.1 0 (ex0 d)
    have eg : ∀ c, ex0 (fun c : Fin N.L0.c.k => (g c : K)) c = g c := fun c => by
      unfold ex0; split_ifs with k; rfl
      rw [show g c = 0 by by_contra n; exact k ((z.cols c).1 (.inl (sg c n)))]; rfl
    refine ⟨(0, 0, fun c => g c), fun ω => ⟨?_, funext fun q => ?_⟩⟩
    · simp only [uE, fp, Prod.fst_add, add_zero, Prod.mk.injEq, true_and, and_true, pa, trunc, eg]
      funext i; rw [show g (Z.sq i) = 0 by by_contra n; exact (z.cols _).2 ⟨sg _ n, (z.sq i i.2).1⟩]; simp
    · have := e2 q q.2; rw [ex0, dif_pos q.2] at this
      rw [funext (fp ω _).2.2]
      simp only [eg, Pi.add_apply, ← this, prw, mle, mle_add]
end
variable {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))} {Rel : S → (ℕ → T2 K) → Prop} {Y : Pre K Cell} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {η : N.L0.H} {f p f' p' : ℕ → K} (z : Z.TZ N Y Fq Mc Ac Rc JR p0) {cs : ℕ → Cell} {X1 X2 W1 W2 o1 b1 b1' o2 F F'}
variable {ε : ℝ} (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (H : ∀ g U, AL enc g (Y.q U) (pre x))
include z h hd H
theorem coreE {D D'} (B : Z.BdA N dX Y x Fq p0 D) (B' : Z.BdA N dX Y x Fq p0 D') (e : N.L0.pin (cs 1) = some η) (r0 : Z.RunU N dX pre Y x enc η f p cs W1 W2 o1 b1 o2 F)
    (g4 : T4L N Fq Mc η []) {n} (hn : n ≤ W1.length + W2.length + 2) (g0 : W1.length + W2.length + 2 < n + (44 + 2 * P.no) → eqT o2.1.1 p0 ≠ 0) (g2 : W1.length + W2.length + 2 < n + 17 → TXs JR o2) (md md') (φ : _ → Prop) :
    (pr fun ω : Z.Om N Y Fq => φ ((trace (fx cs) (Z.front N dX pre Y x enc md (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2)) []).take n)) =
      pr fun ω : Z.Om N Y Fq => φ ((trace (fx cs) (Z.front N dX pre Y x enc md' (Z.fO N Y Fq Mc Ac Rc D' ω) (ex0 ω.2.2)) []).take n) := by
  choose X1 X2 b F r using fun D (B : Z.BdA N dX Y x Fq p0 D) (ω : Z.Om N Y Fq) => run_syncU (f := Z.fO N Y Fq Mc Ac Rc D ω) z h hd H r0 (ex0 ω.2.2)
  simp only [trace_play _ _ _ _ (front_run e (r _ B _)), trace_play _ _ _ _ (front_run e (r _ B' _))]
  obtain ⟨-, ⟨l1, l2, l3, so⟩, -⟩ := pairU z h.2 r0 r0
  let tv := fun x : List (List (Tg K)) => (((x.flatten.filter (·.1.isSome)).map (·.2)).getD · 0)
  have d1e : ∀ D ω, d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D ω) = d1 (P := P) N dX x (D ω.1) := fun D ω => by unfold d1; rw [(fO_env z ω).1]
  have x1 : ∀ D B ω, tv (X1 D B ω) = tv (X1 D B 0) := fun D B ω => by
    simp only [tv, (pairU z h.2 (r D B ω) (r D B 0)).1.2.2.2.1 ⟨fun l I => by rw [(fO_env (dX := dX) (x := x) z _).2, (fO_env (dX := dX) (x := x) z _).2, (B.fix _ _).1], by
      have := (B.fix ω.1 (0 : Z.Om N Y Fq).1).2; rwa [(fO_env z _).1, (fO_env z _).1]⟩]
  have w1 : ∀ D B D' B' ω ω', (∀ j, tv (X1 D B 0) j.1 + ω.1.1 j = tv (X1 D' B' 0) j.1 + ω'.1.1 j) → (X1 D B ω).map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D ω))))) =
      (X1 D' B' ω').map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D' ω'))))) := fun D B D' B' ω ω' u => by
    have := (pairU z h.2 (r D B ω) (r D' B' ω')).1
    exact map_eq this.1 (pads_eq this.2 (this.2.2.2.2 trivial) fun j => by rw [d1e, d1e, B.pad, B'.pad]; have := u j; rwa [← x1 D B ω, ← x1 D' B' ω'] at this)
  have U := fun D B => uniE (t1 := tv (X1 D B 0)) (t2 := fun ω => tv (X2 D B ω)) z B g0 ⟨l1, l2, l3⟩ so g2 g4 fun ω ω' a c => by
    simp only [tv, (pairU z h.2 (r D B ω) (r D B ω')).2.2.2.2.2.1 ⟨join_det _ _ _ _ _ _ _ (r D B ω).b (r D B ω').b (by rw [w1 D B D B ω ω' fun j => by rw [a]]), c⟩]
  have : Nonempty (Z.Om N Y Fq) := ⟨0⟩
  refine @Unif.eq _ _ _ _ _ _ (_) _ _ _ _ (U D B) (U D' B') _ _ (fun ω ω' u => ?_) φ
  simp only [uE, Prod.mk.injEq, true_and, funext_iff, Subtype.forall] at u
  obtain ⟨⟨⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, u6⟩, u7⟩ := u
  have k1 := w1 D B D' B' ω ω' u1
  have R := r D B ω; have R' := r D' B' ω'
  generalize Z.fO N Y Fq Mc Ac Rc D ω = f, Z.fO N Y Fq Mc Ac Rc D' ω' = f', (ex0 ω.2.2 : ℕ → K) = p, (ex0 ω'.2.2 : ℕ → K) = p' at *
  have pr : ∀ q < N.L0.np, PR N η f p q = PR N η f' p' q := fun q l => funext fun ρ => by
    unfold PR; split_ifs with a; exacts [u6 ⟨ρ, a⟩ ⟨q, l⟩, u7 ⟨q, l⟩]
  have sl : ∀ rs, ∀ q < N.L0.np, slp N η (PR N η f p) rs q = slp N η (PR N η f' p') rs q := fun rs q l => by unfold slp; rw [pr q l]
  have pm : pinm N η (PR N η f p) = pinm N η (PR N η f' p') := by unfold pinm; rw [vec_congr (sl []), vec_congr fun q l => by rw [pr q l]]
  have t := (pairU z h.2 R R').2.2
  have hp : ∀ j : Fin (List.range' 0 (Z.k4 + 14)).length, tv (X2 D B ω) j + pa N.L0.nv Z.sq p (List.range' 0 (Z.k4 + 14))[j] = tv (X2 D' B' ω') j + pa N.L0.nv Z.sq p' (List.range' 0 (Z.k4 + 14))[j] :=
    fun j => by simpa using u4 ⟨j, by simpa using j.2⟩
  have n1 := congrArg List.length (pairU z h.2 R' r0).1.1; have n2 := congrArg List.length (pairU z h.2 R' r0).2.2.1; have n3 := congrArg List.length t.1
  simp only [List.length_map] at n1 n2 n3
  have fin : ∀ a c a' c', X2 D B ω = a ++ c → X2 D' B' ω' = a' ++ c' → c.length = c'.length → n + c.length ≤ W1.length + W2.length + 2 → cl a = cl a' → ∀ m m' : List (List K),
      ([[], pinm N η (PR N η f' p')] ++ ((X1 D' B' ω').map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f')))) ++ (X2 D B ω).map (·.map (ap (pa N.L0.nv Z.sq p)))) ++ m).take n =
      ([[], pinm N η (PR N η f' p')] ++ ((X1 D' B' ω').map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f')))) ++ (X2 D' B' ω').map (·.map (ap (pa N.L0.nv Z.sq p')))) ++ m').take n := fun a c a' c' e e' l ln k m m' => by
    simp only [tv] at hp
    have t1 := t.1; have t2 := t.2
    rw [e, e'] at t1 t2 hp n3 ⊢; rw [e'] at n2
    simp only [List.length_append] at n2 n3
    rw [List.map_append, List.map_append, pre_eq t1 (by omega) t2 k hp]
    simp only [← List.append_assoc]
    rw [List.append_assoc _ _ m, List.append_assoc _ _ m', List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (l₂ := _ ++ m') (by simp; omega)]
  obtain ⟨_, e1, A, B1, C, e2, a1, a2, a3, a4⟩ := q2_sh _ _ _ R.c
  obtain ⟨_, e1', A', B1', C', e2', a1', a2', a3', a4'⟩ := q2_sh _ _ _ R'.c
  replace e2 := (List.append_cancel_left e1).trans e2; replace e2' := (List.append_cancel_left e1').trans e2'
  rw [k1, pm, List.append_assoc _ [_], List.append_assoc _ [_]]
  by_cases s2 : W1.length + W2.length + 2 < n + (44 + 2 * P.no); swap
  · exact fin _ _ _ _ e2 e2' (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) (a1.trans a1'.symm) _ _
  by_cases s3 : W1.length + W2.length + 2 < n + 17; swap
  · refine fin _ _ _ _ (e2.trans (List.append_assoc _ _ _).symm) (e2'.trans (List.append_assoc _ _ _).symm) (by omega) (by omega) ?_ _ _
    rw [cl_app, cl_app, a1, a1', a2, a2']
    exact congrArg _ (List.map_congr_left fun i m => congrArg _ (u2 ⟨i, List.mem_range.mp m⟩ s2))
  · exact fin _ [] _ [] (List.append_nil _).symm (List.append_nil _).symm rfl hn (t.2.2.2.2 ⟨fun i l => u2 ⟨i, l⟩ s2, fun c l => u3 ⟨c, l⟩ s3, sl⟩) _ _
end MkG
end TowerProofs
