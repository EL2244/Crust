import TowerZeroKnowledge.PadCensus
/-! A builder with NO honesty: any table of symbols (rows, calls and claims may be false) can be rewritten with all pads, and its masked words are uniform. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
namespace MkG
variable {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (Y : Pre K Cell) (x : S) (Fq : Subfield K) (p0 : ℕ) (D : Z.La N Y → ℕ → K)
structure Bd0 : Prop where
  mem : ∀ α i, D α i ∈ Fq ∧ (128 * N.L0.c.k ≤ i → D α i = 0)
  fix : ∀ α β, N.Y.WE Z.fi N.nJ (N.bits (D α)) (N.bits (D β)) ∧ Y.E (fun j => P.val (P.env (dX x) N.nJ (N.bits (D α)) j)) fun j => P.val (P.env (dX x) N.nJ (N.bits (D β)) j)
  pad : ∀ α (j : Fin (Z.I1 N Y).length), pa P.n Z.sw (d1 (P := P) N dX x (D α)) (Z.I1 N Y)[j] = α.1 j
  rab : ∀ α δ, ∀ j < 2 ^ P.ln, ∀ i : Fin 2, ∀ q < 2 ^ P.n, P.val (P.env (dX x) N.nJ (N.bits (D (α + (0, δ)))) j) i q = P.val (P.env (dX x) N.nJ (N.bits (D α)) j) i q + if q = p0 then δ i else 0
variable {Z N dX Y x Fq p0 D} {Mc Ac Rc JR} {Rel : S → (ℕ → T2 K) → Prop}
theorem Bd.to0 (B : Z.Bd N dX Rel Y x Fq p0 D) : Z.Bd0 N dX Y x Fq p0 D := ⟨B.mem, B.fix, B.pad, B.rab⟩
section
variable {ι : Type} {b u X bt rd} {val : Z.La N Y → ι → K}
theorem bd0_ex (z : Z.TZ N Y Fq Mc Ac Rc JR p0) (C : Z.Cen N dX Rel Y x p0 b u X bt rd val) {f : ℕ → K} (H : ∀ i, f i ∈ Fq) (m : ∀ i, 128 * N.L0.c.k ≤ i → f i = 0) :
    ∃ D, Z.Bd0 N dX Y x Fq p0 D ∧ ∀ α i, ∀ c < 32, N.cd (D α i) c = N.cd (f i) c ∨ ∃ w, ∃ k < 128, ∃ j < 2 ^ P.ln, P.pl j (b w) = some (i / 64) ∧ N.sp.ug (u w k) = i % 64 ∧ N.sp.uc (u w k) = c := by
  let hit := fun i c (y : ι × ℕ) => y.2 < 128 ∧ (∃ j < 2 ^ P.ln, P.pl j (b y.1) = some (i / 64)) ∧ N.sp.ug (u y.1 y.2) = i % 64 ∧ N.sp.uc (u y.1 y.2) = c
  let B := fun α i c => if h : ∃ y, hit i c y then bt (val α h.choose.1) h.choose.2 else N.cd (f i) c
  let D := fun α i => ∑ c ∈ range 32, N.TF c * B α i c
  have bB : ∀ α i c, Bit (B α i c) := fun α i c => by simp only [B]; split_ifs; exacts [C.bit.1 _ _, z.tf.2.1 _ _]
  have mD : ∀ α i, D α i ∈ Fq := fun α i => sum_mem fun c l => mul_mem (z.tf.2.2.2.1 c (mem_range.mp l)) (by rcases bB α i c with e | e <;> rw [e]; exacts [zero_mem _, one_mem _])
  have off : ∀ α i, (∀ w, ∀ j < 2 ^ P.ln, P.pl j (b w) ≠ some (i / 64)) → D α i = f i := fun α i n =>
    Eq.trans (sum_congr rfl fun c _ => congrArg _ (dif_neg fun ⟨y, _, ⟨j, l, e⟩, _⟩ => n _ j l e)) (z.tf.2.2.1 _ (H i)).symm
  have dv : ∀ a J, (N.sp.ug a + 64 * J) / 64 = J ∧ (N.sp.ug a + 64 * J) % 64 = N.sp.ug a := fun a J => by have := z.ug a; omega
  have we : ∀ α, N.Y.WE Z.fi N.nJ (N.bits (D α)) (N.bits f) := fun α l I => funext fun n => by
    unfold Sys.wv; cases e : N.Y.pl l _ _ _ _ with | none => rfl | some J => ?_
    simp only [TowerProofs.rd, Core.bits]
    rw [off α _ fun w j a y => by obtain ⟨_, -, k, -, -, -, t⟩ := C.pl w j a; rw [(dv _ _).1, k] at y; cases y; exact t _ _ _ e]
  have un : ∀ j < 2 ^ P.ln, ∀ c < 2 ^ P.no, ∀ a < 2 ^ 11, ∀ J, P.pl j c = some J → ∀ y, hit (N.sp.ug a + 64 * J) (N.sp.uc a) y → c = b y.1 ∧ a = u y.1 y.2 := fun j l c lc a la J e y ⟨y1, ⟨j', l', y2⟩, y3, y4⟩ => by
    obtain ⟨_, -, k, -, t, -⟩ := C.pl y.1 j' l'
    rw [(dv _ _).1, k] at y2; cases y2
    exact ⟨t j l c lc e, (C.sp a la).2 _ (C.inj _ _ y1).2.1 ((dv a J).2 ▸ y3.symm) y4.symm⟩
  have vl : ∀ α, ∀ j < 2 ^ P.ln, ∀ k q, P.val (P.env (dX x) N.nJ (N.bits (D α)) j) k q = (rd k q).elim (P.val (P.env (dX x) N.nJ (N.bits f) j) k q) (val α) := fun α j l k q => by
    rw [Slot.val_eq]
    cases e : rd k q with
    | none =>
      rw [Option.elim_none, Slot.val_eq]
      refine sum_congr rfl fun y n => ?_
      rw [mem_product, mem_range, mem_range] at n; obtain ⟨n1, n2⟩ := n
      unfold Slot.env; cases r : P.pl j y.2 with | none => rfl | some J => ?_
      by_cases h : ∃ v, hit (N.sp.ug y.1 + 64 * J) (N.sp.uc y.1) v
      · obtain ⟨v, h⟩ := h; obtain ⟨a, c⟩ := un j l _ n2 _ n1 J r v h; rw [show P.F k q y.2 y.1 = 0 by rw [a, c]; exact (C.fm k q).2 e _ _ h.1, mul_zero, mul_zero]
      · simp only [TowerProofs.rd, Core.bits, cd_eq z (mD α _) (bB α _) rfl _ (C.sp _ n1).1, B, dif_neg h]
    | some w =>
      obtain ⟨J, lJ, r, -, -, x0, -⟩ := C.pl w j l
      simp only [(C.fm k q).1 w e, mul_sum, Option.elim_some]
      rw [sum_comm, ← C.bit.2 (val α w)]
      refine sum_congr rfl fun i n => ?_
      have n := mem_range.mp n; have t := C.inj w i n
      have h : ∃ v, hit (N.sp.ug (u w i) + 64 * J) (N.sp.uc (u w i)) v := ⟨(w, i), n, ⟨j, l, (dv _ _).1.symm ▸ r⟩, (dv _ _).2.symm, rfl⟩
      have := un j l _ t.1 _ t.2.1 J r _ h.choose_spec
      have := t.2.2 _ _ h.choose_spec.1 this.1 this.2
      rw [sum_eq_single_of_mem (u w i, b w) (by rw [mem_product, mem_range, mem_range]; exact ⟨t.2.1, t.1⟩) fun y _ a => by rw [if_neg fun c => a (Prod.ext c.2 c.1), mul_zero], if_pos ⟨rfl, rfl⟩, mul_comm]
      simp only [Slot.env, r, x0, add_zero, TowerProofs.rd, if_pos lJ, Core.bits, cd_eq z (mD α _) (bB α _) rfl _ (C.sp _ t.2.1).1, B, dif_pos h, ← this.1, ← this.2]
  have gq : ∀ α β, ∀ j < 2 ^ P.ln, ∀ q < 2 ^ P.n, Slot.G (P.val (P.env (dX x) N.nJ (N.bits (D α)) j)) q = Slot.G (P.val (P.env (dX x) N.nJ (N.bits (D β)) j)) q := fun α β j l q lq => by
    simp only [Slot.G, vl _ j l]
    rcases C.row q lq with n | ⟨_, _, _, e0, e1, e2, e, -⟩
    · simp only [n 0 (by omega), n 1 (by omega), n 2 (by omega), Option.elim_none]
    · simp only [e0, e1, e2, Option.elim_some, e, CharTwo.add_self_eq_zero]
  have pd : ∀ α, ∀ j < 2 ^ P.ln, ∀ i : Fin (Z.I1 N Y).length, pa P.n Z.sw (P.val (P.env (dX x) N.nJ (N.bits (D α)) j) 3) (Z.I1 N Y)[i] = α.1 i := fun α j l i => by
    obtain ⟨a, w, e, t⟩ := C.pad i; rw [pa, trunc, if_pos a, vl α j l, e]; exact t α
  refine ⟨D, ⟨
    fun α i => ⟨mD α i, fun l => (off α i fun w j a y => by obtain ⟨_, -, k, t, -⟩ := C.pl w j a; rw [k] at y; cases y; omega).trans (m i l)⟩,
    fun α β => ⟨fun l I => (we α l I).trans (we β l I).symm, (C.rel _ _ fun j l q lq => ⟨gq α β j l q lq, fun e => by rw [vl α j l, vl β j l, e]; rfl⟩).1⟩,
    fun α => pd α 0 (by positivity), fun α δ j l i q lq => ?_⟩, fun α i c l => (Classical.em (∃ y, hit i c y)).symm.imp (fun n => (cd_eq z (mD α i) (bB α i) rfl c l).trans (dif_neg n))
      fun ⟨y, a, ⟨j, lj, e⟩, t⟩ => ⟨y.1, y.2, a, j, lj, e, t⟩⟩
  · have := C.rab α δ i q lq
    rw [vl _ j l, vl _ j l]; cases e : rd i q with
    | none => rw [e] at this; simp only [Option.elim_none, zero_add] at this ⊢; rw [← this, add_zero]
    | some w => rwa [e] at this
end
variable (z : Z.TZ N Y Fq Mc Ac Rc JR p0) (B : Z.Bd0 N dX Y x Fq p0 D)
include B in
theorem fO_mem0 (ω i) : Z.fO N Y Fq Mc Ac Rc D ω i ∈ Fq := add_mem (B.mem _ _).1 (by split_ifs; exacts [Subtype.mem _, zero_mem _])
include z B
noncomputable def uT0 (η : N.L0.H) (o : O2 K) (y : K) (w : N.L0.Q) (t1 : ℕ → K) (t2 : Z.Om N Y Fq → ℕ → K) (ω : Z.Om N Y Fq) : Z.Th N Y Fq Ac w := let f := Z.fO N Y Fq Mc Ac Rc D ω
  ((((((((), fun j => t1 j + ω.1.1 j), fun i => mle o.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f) o.1.2) i)), fun c => sW N.nJ o.2.1.2 (fun i => N.cd (f i)) c, ip N.L0.nv (folds o.2.2 o.2.1.1) (folds o.2.2 f)),
    fun i => t2 ω i + pa N.L0.nv Z.sq (ex0 ω.2.2) i), fun c => D2 f (ex0 ω.2.2) o.2.2 y c.1),
    fun ρ => (fun a => ⟨N.L0.c.enc a.1 fun I => f (ρ + 128 * I), enc_mem z (fun _ => fO_mem0 B _ _) _⟩, fun q => prw N η q fun c => f (ρ + 128 * c))), fun c => D2 f (ex0 ω.2.2) o.2.2 y c.1)
theorem uni0 {η o y w t1 t2} (g0 : eqT (o : O2 K).1.1 p0 ≠ 0) (l : o.1.1.length = P.n ∧ o.1.2.length = P.ln ∧ o.2.2.length = 7) (so : ∀ i, Mc (i / 128) ∨ Ac (i / 128) → o.2.1.1 i = 0 ∧ o.2.1.2 i = 0)
    (g2 : TTests Fq JR o) (gy : y ≠ 0 ∧ y ≠ 1) (g4 : T4' N Fq Mc η w)
    (ht : ∀ ω ω', ω.1 = ω'.1 → (∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → Z.fO N Y Fq Mc Ac Rc D ω i = Z.fO N Y Fq Mc Ac Rc D ω' i) → t2 ω = t2 ω') : Unif (uT0 z B η o y w t1 t2) := by
  have fe : ∀ ω, P.fenv (dX x) N.nJ (N.bits (Z.fO N Y Fq Mc Ac Rc D ω)) = P.fenv (dX x) N.nJ (N.bits (D ω.1)) := fun ω => by unfold Slot.fenv; rw [(fO_env z ω).1]
  have fp : ∀ (ω : Z.Om N Y Fq) e, Z.fO N Y Fq Mc Ac Rc D (ω + (0, 0, e)) = Z.fO N Y Fq Mc Ac Rc D ω ∧ t2 (ω + (0, 0, e)) = t2 ω ∧ ∀ c, ex0 (ω + (0, 0, e)).2.2 c = ex0 ω.2.2 c + ex0 e c := fun ω e => by
    have : Z.fO N Y Fq Mc Ac Rc D (ω + (0, 0, e)) = Z.fO N Y Fq Mc Ac Rc D ω := funext fun i => by simp [fO]
    exact ⟨this, ht _ _ (by simp) fun _ _ => by rw [this], fun c => by unfold ex0; split_ifs <;> simp⟩
  have sk : ∀ i : Fin (Z.k4 + 14), Z.sq i < N.L0.c.k ∧ Z.sq i < 2 ^ N.L0.nv := fun i => by have := (z.cols _).1 (.inr (.inl (z.sq i i.2).1)); have := z.k.2.2.1; omega
  have lo : ∀ (δ : ℕ → Fq) (s : ∀ i, δ i ≠ 0 → Mc (i / 128) ∨ Ac (i / 128)) ω, (uT0 z B η o y w t1 t2 (ω + ((0, fun i => δ i, 0) : Z.Om N Y Fq))).1.1.1 = (uT0 z B η o y w t1 t2 ω).1.1.1 := fun δ s ω => by
    have e : ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → Z.fO N Y Fq Mc Ac Rc D (ω + ((0, fun i => δ i, 0) : Z.Om N Y Fq)) i = Z.fO N Y Fq Mc Ac Rc D ω i := fun i n => by
      rw [fO_add z δ fun i k => (s i k).imp_right .inl, Pi.add_apply, show δ i = 0 by by_contra k; exact n (s i k)]; simp
    simp only [uT0, fe, ht _ _ (by simp) e, fold_col (C := fun c => Mc c ∨ Ac c) (fun i k => (so i k).1) e _ l.2.2.le, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk.injEq, true_and, and_true]
    funext c; unfold sW ip
    exact sum_congr rfl fun i _ => by by_cases k : Mc (i / 128) ∨ Ac (i / 128); exacts [by rw [(so i k).2, zero_mul, zero_mul], by beta_reduce; rw [e i k]]
  have d2 : ∀ (f δ p : ℕ → K) c, D2 (f + δ) p o.2.2 y c = D2 f p o.2.2 y c + (1 - y) * ∑ ρ ∈ range 128, eqT o.2.2 ρ * δ (ρ + 128 * c) := fun f δ p c => by simp only [D2, folds_add, folds7 l.2.2 δ]; ring
  refine Unif.add (ψ := fun ω => (uT0 z B η o y w t1 t2 ω).1) (Unif.add (ψ := fun ω => (uT0 z B η o y w t1 t2 ω).1.1) (Unif.add (ψ := fun ω => (uT0 z B η o y w t1 t2 ω).1.1.1)
    (Unif.add (ψ := fun ω => (uT0 z B η o y w t1 t2 ω).1.1.1.1) (Unif.add (ψ := fun ω => (uT0 z B η o y w t1 t2 ω).1.1.1.1.1) (Unif.add (ψ := fun ω => (uT0 z B η o y w t1 t2 ω).1.1.1.1.1.1)
    (Unif.add Unif.unit _ fun d => ⟨((d, 0), 0), fun ω => ⟨rfl, funext fun j => by simp [add_assoc]⟩⟩) _ fun d => ⟨((0, fun i => d i / eqT o.1.1 p0), 0), fun ω => ⟨by simp [uT0], funext fun i => ?_⟩⟩) _ fun d => ?_) _ fun d =>
    ⟨(0, 0, fun c => ∑ i, pt1 (Z.sq i.1) (d i) c), fun ω => ⟨by simp [uT0, fp], funext fun i => ?_⟩⟩) _ fun d => ?_) _ fun d => ?_) _ fun d =>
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
    refine ⟨(0, fun i => δ i, 0), fun ω => ⟨by simp [uT0, fe], ?_⟩⟩
    rw [fO_add z δ fun i n => by
      obtain ⟨c, -, y⟩ := exists_ne_zero_of_sum_ne_zero (s := range 32) (f := fun c => N.TF c * if i ∈ T c then 1 else 0) fun e => n (Subtype.ext e); exact .inr (.inr (z.jr i (sT c (by by_contra k; simp [k] at y))))]
    refine Prod.ext (funext fun c => ?_) ?_
    · have := fun i => cd_eq z (add_mem (fO_mem0 (Mc := Mc) (Ac := Ac) (Rc := Rc) B ω i) (δ i).2) (β := fun c => N.cd (Z.fO N Y Fq Mc Ac Rc D ω i) c + if i ∈ T c then 1 else 0)
        (fun c => by rcases z.tf.2.1 (Z.fO N Y Fq Mc Ac Rc D ω i) c with y | y <;> split_ifs <;> simp [y, Bit, CharTwo.add_self_eq_zero])
        (by simp only [mul_add, sum_add_distrib, ← z.tf.2.2.1 _ (fO_mem0 B ω i), δ]) c c.2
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
    all_goals simp only [uT0, fO_add z δ fun i n => .inl (sg _ _ n), d2, Prod.snd_add, Prod.fst_add, add_zero, Pi.add_apply, dr, Subfield.coe_add]
    · rw [sum_eq_zero fun ρ m => ?_, mul_zero, add_zero]
      rw [dr ⟨ρ, mem_range.mp m⟩, show g _ _ = 0 by by_contra n; exact (z.cols _).2 ⟨sg _ _ n, c.2⟩]; simp
    · have k : ∃ b : {a : Fin N.L0.c.n // a ∈ N.L0.ps w}, b.1.1 = a.1.1 := ⟨a, rfl⟩
      have := e1 ρ a.1 a.2; rw [dif_pos k, show k.choose = a from Subtype.ext (Fin.ext k.choose_spec)] at this
      simp only [← this, Code.enc, add_mul, sum_add_distrib]
    · have := e2 ρ q q.2; rw [ex0, dif_pos q.2] at this
      simp only [← this, prw, mle, mle_add]
  · simp only [uT0, fp, Prod.fst_add, add_zero, Prod.mk.injEq, true_and, and_true, D2, pa, trunc]
    exact ⟨funext fun i => by simp [ex0, sk i, (z.sq i i.2).1], funext fun c => by simp [ex0, c.2]⟩
end MkG
#print axioms MkG.bd0_ex
#print axioms MkG.uni0
end TowerProofs
