import PolyMultipliers.LevelCertificateRows
/-! The final sumchecks of the last level prove the merged equation. -/
open Polynomial Finset Module
open scoped Classical
namespace PolyMultLevels
variable {F : Type} [Field F] {N m n : ℕ}

lemma coef_iff {p : F[X]} (hp : p.degree < (2 ^ m : ℕ)) (c : (Fin m → Bool) → F) :
    coef m p = c ↔ p = ∑ a, C (c a) * ∏ j, bif a j then tower F j else 1 := by
  obtain ⟨σ, -, hb⟩ := tower_split (B := F) m
  have key : ∀ c : (Fin m → Bool) → F, (p = ∑ a, C (c a) * ∏ j, bif a j then tower F j else 1) ↔
      σ.b.equivFun ⟨p, mem_degreeLT.2 hp⟩ = c := fun c => by
    rw [← LinearEquiv.eq_symm_apply, Basis.equivFun_symm_apply, Subtype.ext_iff]
    simp only [← hb, ← smul_eq_C_mul, Submodule.coe_sum, Submodule.coe_smul]
  rw [key, (key (coef m p)).1 (Classical.epsilon_spec (p := fun c : (Fin m → Bool) → F =>
    p = ∑ a, C (c a) * ∏ j, bif a j then tower F j else 1) ⟨_, (key _).2 rfl⟩)]

/-- degree at most `d i` in the variable `i` -/
def Deg (d : Fin N → ℕ) (P : (Fin N → F) → F) : Prop :=
  ∀ i x, ∃ q : F[X], q.natDegree ≤ d i ∧ ∀ a, P (Function.update x i a) = q.eval a

namespace Deg
variable {d d' : Fin N → ℕ} {P P' : (Fin N → F) → F}
lemma const (c : F) : Deg d fun _ => c := fun _ _ => ⟨C c, by simp, by simp⟩
lemma mono (h : Deg d P) (hd : d ≤ d') : Deg d' P := fun i x =>
  let ⟨q, a, b⟩ := h i x; ⟨q, a.trans (hd i), b⟩
lemma add (h : Deg d P) (h' : Deg d P') : Deg d fun x => P x + P' x := fun i x =>
  let ⟨q, a, b⟩ := h i x; let ⟨q', a', b'⟩ := h' i x
  ⟨q + q', natDegree_add_le_of_degree_le a a', by simp [b, b']⟩
lemma mul (h : Deg d P) (h' : Deg d' P') : Deg (d + d') fun x => P x * P' x := fun i x =>
  let ⟨q, a, b⟩ := h i x; let ⟨q', a', b'⟩ := h' i x
  ⟨q * q', natDegree_mul_le.trans (add_le_add a a'), by simp [b, b']⟩
lemma cmul (c : F) (h : Deg d P) : Deg d fun x => c * P x := ((const c).mul h).mono (zero_add d).le
lemma sum {ι : Type} [Fintype ι] {P : ι → (Fin N → F) → F} (h : ∀ j, Deg d (P j)) :
    Deg d fun x => ∑ j, P j x := fun i x => by
  choose q a b using fun j => h j i x
  exact ⟨∑ j, q j, natDegree_sum_le_of_forall_le _ _ fun j _ => a j, by simp [b, eval_finsetSum]⟩
lemma prod (e : Fin m → Fin N) {f : Fin m → F → F} (h : ∀ b, ∃ α β, ∀ y, f b y = β * y + α) :
    Deg (∑ b, Pi.single (e b) 1) fun x => ∏ b, f b (x (e b)) := fun i x => by
  choose α β h using h
  refine ⟨∏ b, if i = e b then C (β b) * X + C (α b) else C (f b (x (e b))), (natDegree_prod_le _ _).trans
    ?_, fun a => ?_⟩
  · rw [Finset.sum_apply]
    refine sum_le_sum fun b _ => ?_
    rw [Pi.single_apply]
    split_ifs
    exacts [natDegree_linear_le, (natDegree_C _).le]
  · rw [eval_prod]
    refine prod_congr rfl fun b _ => ?_
    by_cases hb : i = e b
    · simp [hb, h]
    · simp [hb, Ne.symm hb]
lemma eqv (e : Fin m → Fin N) (a : Fin m → Bool) :
    Deg (∑ b, Pi.single (e b) 1) fun x : Fin N → F => ∏ b, bif a b then x (e b) else 1 + x (e b) :=
  prod e (f := fun b y => bif a b then y else 1 + y) fun b => by
    cases a b
    exacts [⟨1, 1, fun y => by simp [add_comm]⟩, ⟨0, 1, by simp⟩]
lemma ten (e : Fin m → Fin N) (s : Fin m → F) :
    Deg (∑ b, Pi.single (e b) 1) fun x : Fin N → F => ∏ b, (1 + x (e b) + x (e b) * s b) :=
  prod e (f := fun b y => 1 + y + y * s b) fun b => ⟨1, 1 + s b, fun y => by ring⟩
lemma mle (e : Fin m → Fin N) (f : (Fin m → Bool) → F) :
    Deg (∑ b, Pi.single (e b) 1) fun x => PolyMultLevels.mle f fun b => x (e b) := sum fun a => (eqv e a).cmul _
end Deg

lemma pow_bits (α : F) (i m : ℕ) :
    (∏ b : Fin m, bif i.testBit b then α ^ 2 ^ (b : ℕ) else 1) = α ^ (i % 2 ^ m) := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Nat.mod_pow_succ, pow_add, ← Nat.toNat_testBit]
    simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, ih, Fin.val_last]
    cases i.testBit m <;> simp

lemma tower_map {K : Type} [Field K] (f : K →+* F) (j : ℕ) : (tower K j).map f = tower F j := by
  induction j with
  | zero => exact map_X f
  | succ j ih => simp [tower, ih]

variable [CharP F 2]
lemma eq_bool (a b : Fin m → Bool) : (∏ j, bif a j then (bif b j then (1 : F) else 0) else
    1 + bif b j then 1 else 0) = if a = b then 1 else 0 := by
  rw [prod_congr rfl fun j _ => show _ = if a j = b j then (1 : F) else 0 by
    cases a j <;> cases b j <;> simp [CharTwo.add_self_eq_zero], Fintype.prod_boole]
  congr! 1
  exact funext_iff.symm
lemma ten_bool (b : Fin m → Bool) (s : Fin m → F) : (∏ j, (1 + (bif b j then (1 : F) else 0) +
    (bif b j then 1 else 0) * s j)) = ∏ j, bif b j then s j else 1 :=
  prod_congr rfl fun j _ => by cases b j <;> simp [CharTwo.add_self_eq_zero]

variable {K Pos O : Type} [Field K] [Algebra K F] [Algebra (ZMod 2) K] [Fintype F] [Fintype Pos]
  {Dom : Finset K} {Λ : Level K F Pos Dom}

omit [CharP F 2] in
lemma part_sum {l : ℕ} {f : F[X]} (hf : f.degree < (2 ^ (l + n) : ℕ)) (x : Dom) :
    ∑ a : Fin n → Bool, (∏ b, bif a b then ev (tower F (l + b)) x else 1) * ∑ u : Fin l → Bool,
      coef (l + n) f (Fin.append u a) * ev (∏ j, bif u j then tower F j else 1) x = ev f x := by
  conv_rhs => rw [(coef_iff hf _).1 rfl, ← (Fin.appendEquiv l n).sum_comp, Fintype.sum_prod_type_right]
  simp only [ev_sum, mul_sum, Fin.appendEquiv_apply, ev_mul, ev_C, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  refine sum_congr rfl fun a _ => sum_congr rfl fun u _ => ?_
  rw [mul_comm, mul_assoc, ev_prod _ fun b : Fin n => bif a b then tower F (l + b) else 1]
  congr 2
  exact prod_congr rfl fun b _ => by cases a b <;> simp

lemma Level.summand_deg (p : Λ.View O) (A : (Fin n → Bool) → F) : Deg (fun _ => 2)
    fun x : Fin (m + n) → F => p.summand A (fun b => x (b.castAdd n)) fun b => x (b.natAdd m) := by
  refine Deg.mono (Deg.add (((Deg.eqv _ fun _ => true).mul ((Deg.mle _ _).mul (Deg.mle _ _))).mono ?_)
    (Deg.sum fun q => ((Deg.ten _ _).mul (Deg.add ((Deg.sum fun i => (Deg.eqv _ _).cmul _).mul
      (Deg.sum fun j => ((Deg.ten _ _).mul (Deg.mle _ _)).cmul _)) (((Deg.eqv _ fun _ => true).mul
        (Deg.mle _ _)).mono le_add_self))).cmul _)) fun i => ?_
  · intro i; simp only [Pi.add_apply]; omega
  · have := congrFun ((Fin.sum_univ_add _).symm.trans (univ_sum_single fun _ : Fin (m + n) => 1)) i
    simp only [Pi.add_apply] at this ⊢
    omega

omit [CharP F 2] in
lemma sumcheck_complete {d : ℕ} : ∀ {P : (Fin n → F) → F}, Deg (fun _ => d) P → (sumcheck d n).Complete
    fun o => o.2 (∑ b : Fin n → Bool, P fun i => bif b i then 1 else 0) (P o.1) := by
  induction n with
  | zero => exact fun _ => show _ = _ by simp [Subsingleton.elim _ ![]]
  | succ n ih =>
    intro P hP
    choose q hq hq' using fun b : Fin n → Bool => hP 0 (Fin.cons 0 fun i => bif b i then 1 else 0)
    simp only [Fin.update_cons_zero] at hq'
    refine ⟨⟨∑ b, q b, mem_degreeLE.2 (degree_le_of_natDegree_le (natDegree_sum_le_of_forall_le _ _
      fun b _ => hq b))⟩, fun a => (Proto.complete_bind _ _).2 ((ih (P := fun x => P (Fin.cons a x))
        fun i x => by simpa only [Fin.cons_update] using hP i.succ (Fin.cons a x)).mono
      fun o ho => ⟨?_, by simpa only [eval_finsetSum, hq'] using ho⟩)⟩
    rw [eval_finsetSum, eval_finsetSum, ← (Fin.consEquiv fun _ => Bool).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1 <;> refine sum_congr rfl fun b _ => (hq' b _).symm.trans (congrArg P (funext ?_)) <;>
      exact Fin.cases rfl fun _ => rfl

section
variable (p : Λ.View O) (c : Linear F Λ.w Λ.l n) (hm : Λ.w ≤ 2 ^ m)
  (hn : 2 ^ Λ.l * Λ.H + max Λ.r (3 * 2 ^ Λ.l - 1) ≤ 2 ^ (Λ.l + n)) (hH : 0 < Λ.H) (hp : p.Short)
include hm hn hH hp
lemma Level.summand_sum : ∑ b : Fin (m + n) → Bool, p.summand c.A
    (fun j => bif b (j.castAdd n) then 1 else 0) (fun j => bif b (j.natAdd m) then 1 else 0) =
    c.c₀ + ∑ q : Fin Λ.t, p.γ ^ ((q : ℕ) + 1) *
      (algebraMap K F (p.U₀ (p.x q)) + Λ.v * algebraMap K F (p.target c.claim (p.x q))) +
    (c.claim.err p.h + ∑ q : Fin Λ.t, p.γ ^ ((q : ℕ) + 1) * p.packed c.claim (p.x q)) := by
  have k0 := Nat.mul_pos Λ.σ.pos hH
  have one : ∑ b : Fin m → Bool, (∏ j, bif b j then (1 : F) else 0) = 1 := by
    simpa only [Bool.cond_true, sum_ite_eq, mem_univ, ite_true] using
      sum_congr rfl fun b (_ : b ∈ univ) => eq_bool (F := F) (m := m) (fun _ => true) b
  have hj : ∀ j : Fin (Λ.r + 1), (cantor F j).degree < (2 ^ (Λ.l + n) : ℕ) := fun j => by
    rw [cantor_deg]; exact_mod_cast (by omega : (j : ℕ) < 2 ^ (Λ.l + n))
  have hg := deg_add_lt (deg_lt_mono (degree_map p.g (algebraMap K F) ▸ hp.1) (by omega))
    (deg_mul_lt (natDegree_C Λ.v).le (degree_map p.g₂ (algebraMap K F) ▸ hp.2)
      (by omega : _ ≤ 2 ^ (Λ.l + n)))
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type_right]
  simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, View.summand, mle, eq_bool,
    ten_bool, mul_boole, sum_ite_eq', mem_univ, ite_true, sum_add_distrib, ← sum_mul, one, one_mul]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm, show c.claim.err p.h = c.c₀ + _ from rfl,
    show ∀ a b c d : F, a + b + (a + c + d) = c + (b + d) from fun a _ _ _ => by
      linear_combination CharTwo.add_self_eq_zero a, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun q _ => ?_)
  simp only [← mul_sum, ← mul_add, sum_add_distrib, ← sum_mul, one, one_mul]
  simp only [mul_add (∏ _, _), sum_add_distrib, part_sum hg]
  refine congrArg _ ((CharTwo.add_cancel_left _ _).symm.trans (congrArg _ (Eq.symm ?_)))
  have : ∀ Y : (Fin m → Bool) → F, ∑ b, (∑ i : Fin Λ.w, if (fun j : Fin m => i.1.testBit j) = b then
      algebraMap K F (p.U i (p.x q)) else 0) * Y b =
      ∑ i, algebraMap K F (p.U i (p.x q)) * Y fun j => i.1.testBit j := fun Y => by
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp
  simp only [this, pow_bits, fun i : Fin Λ.w => Nat.mod_eq_of_lt (i.2.trans_le hm)]
  simp only [mul_sum univ (ι := Fin _), mul_left_comm (∏ _, _)]
  rw [sum_comm, sum_congr rfl fun i _ => sum_comm]
  simp only [← mul_sum, part_sum (hj _)]
  simp only [View.packed, Level.z, map_sub, map_add, map_sum, map_mul, map_pow, ev_sum, ev_mul, ev_C,
    ev_add, ← ev_map, cantor, Polynomial.map_prod, ev_pow, tower_map,
    CharTwo.sub_eq_add, mul_assoc,
    mul_comm _ (algebraMap K F (p.U _ _))]
  ring

theorem Level.final_sound (h : ¬ p.merged c.claim) : (p.final m c).RBR Not :=
  (Proto.rbr_bind _ _).2 (sumcheck_rbr (fun i x => Level.summand_deg (m := m) p c.A i x) (P := fun x =>
    p.summand c.A (fun b => x (b.castAdd n)) fun b => x (b.natAdd m)) fun e => h (add_eq_left.1 ((Level.summand_sum p c hm hn hH hp).symm.trans e)))

theorem Level.final_complete (h : p.merged c.claim) : (p.final m c).Complete id := by
  have := sumcheck_complete (Level.summand_deg (m := m) p c.A)
  rw [Level.summand_sum p c hm hn hH hp, show c.claim.err p.h + _ = 0 from h, add_zero] at this
  exact (Proto.complete_bind _ _).2 this
end

lemma Level.final_of (p : Λ.View O) (c : Linear F Λ.w Λ.l n) {b w l H r t : ℕ}
    (e : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (b, w, l, H, r, t))
    (h : w ≤ 2 ^ m ∧ 2 ^ l * H + max r (3 * 2 ^ l - 1) ≤ 2 ^ (l + n) ∧ 0 < H) :
    p.Short → ¬ p.merged c.claim → (p.final m c).RBR Not := by
  cases e
  exact Level.final_sound p c h.1 h.2.1 h.2.2

open scoped NNReal in
theorem Level.argument {Wit : Type} (Λ : Level K F Pos Dom) {Pa Col At Lab Ext Str Inp : Type} [Fintype Lab] [Fintype Ext]
    [Fintype Inp] [Inhabited Col] {m n : ℕ} {past : IOP Pa} {idx : Pa → ℕ} (hidx : past.Count idx 0)
    {π : Pa → Proto O} {cl : Pa → (ℕ → At → Col) → O → Linear F Λ.w Λ.l n}
    {seen : Pa → O → List (ℕ × At)}
    (loc : ∀ a o U U', (∀ q ∈ seen a o, U q.1 q.2 = U' q.1 q.2) → cl a U o = cl a U' o)
    {ext : Pa × List (At → Col) → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit}
    {Rel : Pa × List (At → Col) → Wit → Prop} {Off : Set (Dom → K)} {ε₁ εζ εq : ℝ≥0}
    {A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit} {pr : Projection K Λ.H}
    (h : (Λ.concreteLevel (past.full []) (fun a => π a.1) (fun a o => (cl a.1 (a.2.getD · default) o).claim)
      ext Off ε₁ εζ εq (fun a p => p.final m (cl a.1 (a.2.getD · default) p.o)) A pr).Knowledge Rel)
    (off : Col → K) (row : Col → Fin Λ.w → K) (hOff : ∀ cols : Dom → Col, off ∘ cols ∈ Off)
    (pos : Dom → At) (fmt : (Λ.iop past π ε₁ εζ εq fun _ _ => sumcheck 2 (m + n)).clear.Format Str
      (Lab × Ext)) {ε : ℝ} (hε : 0 ≤ ε) (hg : Proto.Ground ε _ fmt) (root : Str → Lab)
    (path : At → List Bool) (tag : Inp → Query Col Lab Str) {q : ℕ}
    (adv : Alg Inp (Lab × Ext) (Argument _ Str Col Lab At)) :
    let view := fun (a : Pa) (p : Λ.View O) (U : ℕ → At → Col) => {p with
      U₀ := fun x => off (U (idx a) (pos x)), U := fun i x => row (U (idx a) (pos x)) i}
    let game := adv.bind (verify root ⟨_, fmt, []⟩ tag path
      (fun tr => seen tr.1 tr.2.1.o ++ List.ofFn fun j => (idx tr.1, pos (tr.2.1.x j))) fun tr U =>
        let c := cl tr.1 (fun j => if j < idx tr.1 then U j else default) tr.2.1.o
        tr.2.1.clear c.claim ∧ (view tr.1 tr.2.1 U).ends c tr.2.2)
    game.prog.Bound q → Pr (fun H : Inp → Lab × Ext => ∃ roots tr, game.out H = some (roots, tr) ∧
      let Us := roots.map (descent (game.prog.run tag H []) path)
      ¬ ∃ w ∈ ext (tr.1, Us.dropLast) ((view tr.1 tr.2.1 (Us.getD · default)).array A pr),
        Rel (tr.1, Us.dropLast) w) ≤ q * ε + 3 * q ^ 2 / (2 * Fintype.card Lab) := by
  refine Λ.program (cl := fun a U o => (cl a U o).claim) (later := fun _ _ => sumcheck 2 (m + n))
    (fin := fun a U p o => p.ends (cl a U p.o) o) hidx h off row hOff pos fmt hε hg root path tag _ adv
    fun tr U U' e => ?_
  have e1 := loc tr.1 tr.2.1.o (fun j => if j < idx tr.1 then U j else default)
    (fun j => if j < idx tr.1 then U' j else default) fun q hq => by
      split_ifs
      exacts [e q (List.mem_append_left _ hq), rfl]
  have e2 : ∀ j, U (idx tr.1) (pos (tr.2.1.x j)) = U' (idx tr.1) (pos (tr.2.1.x j)) := fun j =>
    e (_, _) (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))
  simp only [View.clear, View.ends, View.summand, View.target, e1, e2, imp_self]
end PolyMultLevels
