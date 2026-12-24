import Vrf.Qrom.Damp
import Vrf.Qrom.Plant
import Vrf.Qrom.Played
import Vrf.Math.Tables
/-! # More witnesses for damping: cells, tests, other groups and messages -/
noncomputable section
namespace Vrf.Qrom.Damp.Witness
open Classical Common Quantum Quantum.Puncture
open Textbook (Pair Alg Queries pr)
open Textbook.Witness (spot)

/-- The query on eight points at the depth 2, with one cell. The ends find with chance 1/9 and the cell with chance 1/8, the
bound is below 1, and the point that is found is the marked one. A test that never passes does not follow the finds. -/
def Cell : Prop := let A := Puncture.Witness.probe; let L := game spot false Bool; let B := finder L A (game spot true Bool).host all 2 1
  Holds spot A 1 2 0 1 ∧ found spot A 2 1 none = (2 / 9 + Real.log 2 / 8) / (2 + Real.log 2) ∧
  (2 + Real.log (2 : ℕ)) * √(found spot A 2 1 none) < 1 ∧ chance L .closed () B (fun r => ∃ y ∈ r, y.2.1 = y.2.2) = found spot A 2 1 none ∧
  pr (Env.closed.law (aside L.ν (B.shadow () >>= fun r => r.elim (pure false) fun _ => pure false))) (· = true) < found spot A 2 1 none
/-- A random oracle below marks points. World true shows the marks, and world false shows none. -/
def sparse (X : Type) (b : Bool) : Layer Unit (fun _ : X => Bool) Bool Unit (fun _ : X => Bool) Bool :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), fun _ => .ret ((), ()), fun x s => .ask (.inl x) fun v => .ret (b && v, s), fun a _ => .ret a⟩
/-- For each attacker the premises hold, also those of Sound for the test that reads the mark, and the finder is a search for
a mark. So at 2^64 queries, layers and classical calls, answers in any group and marks of chance 2^-160, the bound of AnyGroup
is below 2^-8. One classical call has the gap ε. -/
def Sparse : Prop := ∀ (X : Type) (coin : PMF Bool), let L := sparse X false; let h : Host L := (sparse X true).host
  let E : Env X fun _ => Bool := .random fun _ => coin; let ε := (coin true).toReal
  Twin L h all all 1 ∧ (∀ (A : Alg Unit X Bool Bool) q d n, Queries A q d n → Puncture.Fits L E A all all all 1 q d n ∧
    ∀ D J, chance L E () (finder L A h all D J) (· ≠ none) ≤ Core.work q d (2 * n + 2 * q + 1 : ℕ) * ε) ∧
  (∀ A : Alg Unit X Bool Bool, Queries A (2 ^ 64) (2 ^ 64) (2 ^ 64) → ε ≤ 1 / 2 ^ 160 →
    let B := A.unrolled all (fun _ b => if b then (1 : ZMod 2) else 0) 1
    (2 + Real.log (2 * 2 ^ 64 : ℕ)) * √(chance L E () (finder L B h all (2 * 2 ^ 64) 65) (· ≠ none)) ≤ 1 / 2 ^ 8 ∧
      ∀ P, gap L E () A h P ≤ 1 / 2 ^ 8) ∧
  ∀ x, gap L E () ⟨Wit.one 1, Wit.first 1, fun _ => .ask x .ret⟩ h (· = true) = ε
/-- The attacker that adds modulo 128 is found more often once it is unrolled, as AnyGroup requires at the gap 1. -/
def Unrolled : Prop := let A : Alg Unit (Fin 2) Bool Bool := ⟨wide, plus, fun _ => adding 64⟩
  let B := A.unrolled all (fun _ b => if b then (1 : ZMod 2) else 0) 1
  Holds flip B 128 128 0 5 ∧ Xor B ∧ found flip A 64 5 none < 1 / 50 ∧ 1 / 48 < found flip B 128 5 none
/-- A game that passes each call on. The finder for one message sends one, and not none. -/
def Passes : Prop := let R : Bool → Type := fun _ => Unit
  let L : Layer Unit R Unit Unit R Unit := ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), fun _ => .ret ((), ()),
    fun x s => .ask (.inl x) fun _ => .ret ((), s), fun _ _ => .ret ()⟩
  let A : Attacker Unit Bool R Unit := ⟨Wit.one 1, Wit.first 1, fun _ => .ask true fun _ => .ask false fun _ => .ret ()⟩
  Puncture.Fits L (.fixed fun _ => ()) A id id id 1 0 0 1 ∧ Twin L L.host id id 1 ∧
    ∀ N, Law.Calls (Sum.elim not fun _ => false) ((finder L A L.host id 0 0).tree ()).skel N ↔ 1 ≤ N
/-- Hosts that differ on a message. All other premises hold, the gap is 1 and the finder finds nothing. -/
def NeedsSame : Prop := let L := game flip false Bool; let h : Host L := (game flip true Bool).host; let no {Q} (_ : Q) := false
  let A : Alg Unit (Fin 2) Bool Bool := ⟨Wit.one 1, Wit.first 1, fun _ => .ask 1 .ret⟩
  Puncture.Fits L .closed A no no no 0 0 0 0 ∧ Law.Pointwise no (Sum.elim no fun _ => true) 0 h ∧ Xor A ∧ apartBy flip A = 1 ∧
    chance L .closed () (finder L A h no 0 0) (· ≠ none) = 0
def More : Prop := Cell ∧ Sparse ∧ Unrolled ∧ Passes ∧ NeedsSame

theorem cell : Cell := by
  unfold Cell
  intro A L B
  have F₁ : A.Meets (fun _ => true) (Law.Plain (fun _ => true) · 1) 1 1 0 := (Weak.Witness.sits false).counts
  have F : A.Meets (fun _ => true) (Law.Plain (fun _ => true) · 1) 1 2 0 := ⟨F₁.1, fun i => (F₁.2 i).mono (fun _ u => u) le_rfl one_le_two le_rfl⟩
  have a := Real.log_two_gt_d9; have b := Real.log_two_lt_d9
  have hJ : Real.log (2 : ℕ) ≤ (1 : ℕ) := by push_cast; linarith
  have o (w) (s : spot.Ω) : odd spot w (A.tree ()) s A.start = .ofReal (1 / 8) := by
    refine (odd_single (D := spot) (s := s) (fun _ => rfl) w (Hiding.Wit.last _ _) (Hiding.Wit.flat 8)).trans ?_
    rw [odd_last, add_zero, Finset.sum_eq_single (show Fin 8 from s) (fun x _ hx => by simp [spot, hx]) fun u => (u (Finset.mem_univ _)).elim]
    exact congrArg _ ((if_pos ((spot_iff _ _).2 rfl)).trans (by simp [Hiding.Wit.flat]))
  have w₁ (c) : 1 - ws 2 1 (.inl c) ^ 2 = 8 / 9 := by
    cases c <;> simp [ws, odds, Real.sigmoid, Real.exp_neg, Real.exp_log] <;> norm_num
  have w₂ : 1 - ws 2 1 (.inr 0) ^ 2 = 1 := by simp [ws, odds]
  obtain ⟨g₁, g₂⟩ := grid_holds 2 1 hJ
  have top (j) : grid 2 1 j ≠ ⊤ := PMF.apply_ne_top _ _
  have f : found spot A 2 1 none = (2 / 9 + Real.log 2 / 8) / (2 + Real.log 2) := by
    simp only [found_eq F, stop_zero (F.2 ()), o, Reset.psum_const, kind, mul_zero, zero_add, one_mul, Fintype.sum_sum_type,
      Fintype.sum_bool, Fin.sum_univ_one, w₁, w₂]
    have fin (j x y) : grid 2 1 j * (.ofReal x * .ofReal y) ≠ ⊤ :=
      ENNReal.mul_ne_top (top j) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨fin _ _ _, fin _ _ _⟩) (fin _ _ _), ENNReal.toReal_add (fin _ _ _) (fin _ _ _)]
    simp only [ENNReal.toReal_mul, g₁, g₂, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 8 / 9),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8), ENNReal.toReal_ofReal zero_le_one]
    push_cast; field_simp; ring
  have le : found spot A 2 1 none ≤ 1 / 8 := by rw [f, div_le_iff₀ (by linarith)]; linarith
  refine ⟨holds F hJ, f, ?_, hits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (holds (D := spot) F hJ).1 _ 2 1 (fun s x => x = s) (twin spot)
    fun s x u => by simp [game, spot, u], ?_⟩
  · have : √(found spot A 2 1 none) ≤ 36 / 100 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    push_cast; nlinarith [Real.sqrt_nonneg (found spot A 2 1 none)]
  · have e : (B.shadow () >>= fun r => r.elim (pure false) fun _ => pure false) = (fun _ => false) <$> B.shadow () := by
      rw [Law.map_eq]; exact congrArg _ (funext fun r => by cases r <;> rfl)
    have z : aside L.ν ((fun _ => false) <$> B.shadow ()) = (fun _ => false) <$> aside L.ν (B.shadow ()) := by simp [aside]
    rw [e, z, f, Env.law_map]
    exact lt_of_eq_of_lt (b := 0) (by simp [pr]) (by positivity)

theorem bit_inj {α : Type} (x : α) (_ : all x) : Function.Injective fun b : Bool => if b then (1 : ZMod 2) else 0 := by decide
theorem pr_bind {Q α : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R α) (f : α → Prog Q R Bool) :
    pr (E.law (p >>= f)) (· = true) = E.Pr (p >>= fun r => (· = true) <$> f r) := by
  rw [Env.Pr, ← _root_.map_bind, Env.law_map, ← mean_ind_true, Common.mean_map, mean_ind]; rfl
theorem sparse_holds : Sparse := by
  unfold Sparse
  intro X coin L h E ε
  have pw (b) : Law.Pointwise all (Sum.elim all fun _ => true) 1 (sparse X b).host :=
    fun x s _ => ⟨.ask (.inl x) fun v => .ret (b && v), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  have tw : Twin L h all all 1 := ⟨pw true, fun _ _ u => (u rfl).elim⟩
  have key (A : Alg Unit X Bool Bool) (q d n) (u : Queries A q d n) : Puncture.Fits L E A all all all 1 q d n ∧
      ∀ D J, chance L E () (finder L A h all D J) (· ≠ none) ≤ Core.work q d (2 * n + 2 * q + 1 : ℕ) * ε := by
    have F : Puncture.Fits L E A all all all 1 q d n := ⟨u, pw false, Lifting.tabled_random _ _⟩
    refine ⟨F, fun D J => ?_⟩
    obtain ⟨m, c⟩ := counts _ _ _ _ _ _ _ _ L E () A _ _ _ _ _ _ _ F h D J tw
    have one {p : Prog X (fun _ => Bool) Bool} {n} (v : Law.Calls all p n) : Law.Calls Sum.isLeft (p.serve L.host ()) n := by
      induction p generalizing n with
      | ret a => trivial
      | draw ω k ih => exact fun b hb => ih b (v b hb)
      | ask x k ih => exact ⟨v.1, fun r => ih _ (v.2 _)⟩
    have cnt : Counted all Sum.isLeft 1 q d (2 * n + 2 * q) ((finder L A h all D J).shadow ()) :=
      ⟨_, ⟨m.1, fun i => (caps_of_skel (m.2 i) (Law.calls_mono (c (fun _ u => u) Sum.isLeft n (one (u.2 ()).skel)) (by omega))).mono
        (fun _ w => .of_plain w fun _ _ => rfl) le_rfl le_rfl le_rfl⟩, .refl _⟩
    let ν : (z : X ⊕ Empty) → PMF (Two (fun _ => Bool) (fun _ => Unit) z) | .inl _ => coin | .inr _ => .pure ()
    let lk (g : Table (Two (fun _ : X => Bool) fun _ : Empty => Unit)) : X ⊕ Empty → Prop | .inl x => g (.inl x) = true | .inr _ => False
    have := lucky _ _ _ ν lk _ (fun r => (· = true) <$> r.elim (pure false) fun y => .ask (.inl y.2.1) .ret) Sum.isLeft 1 q d _ 1 ε
      ENNReal.toReal_nonneg ⟨by rintro g (x | x) u <;> first | rfl | exact u.elim, by
        rintro g (x | x)
        · simp [lk, ν, ε, mean_ind_eq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        · exact x.elim⟩ cnt (by rintro (_ | y) <;> simp [Law.Calls, Law.map_eq, Prog.bind, pure]) (by
        rintro g - (_ | y) - r hr v <;> simp [Law.map_eq, Prog.bind, pure, logged, fixed] at hr <;> subst hr
        · simp at v
        · exact ⟨_, List.mem_singleton_self _, v⟩)
    rw [← sound _ _ _ _ _ _ _ _ L E () A _ _ _ _ _ _ _ F h D J (fun x _ => .ask (.inl x) .ret) 1 tw
      (fun _ _ => ⟨rfl, one_pos, fun _ => trivial⟩) fun g x s _ v => by
        cases e : g (.inl x)
        · exact (v (congrArg (fun b => PMF.pure (b, s)) (e.symm :))).elim
        · simp [fixed, e], ← Math.law_beside, besides _ _ _ _ _ (fun _ => coin) L.ν ν _ (fun _ => rfl) fun _ => rfl]
    exact (pr_bind _ _ _).trans_le (by rwa [Nat.cast_one, one_mul, ← Nat.cast_one (R := ℝ), ← Nat.cast_add] at this)
  refine ⟨tw, key, fun A u e => ?_, fun x => ?_⟩
  · intro B
    have a := Real.log_two_gt_d9; have b := Real.log_two_lt_d9
    have l : Real.log (2 * 2 ^ 64 : ℕ) = 65 * Real.log 2 := by rw [← pow_succ', Nat.cast_pow, Real.log_pow]; norm_num
    have any (P) := anyGroup _ _ _ _ _ _ _ _ L E () A _ _ _ _ _ _ _ (key A _ _ _ u).1 (ZMod 2) (fun _ b => if b then 1 else 0) h 65 P tw
      xor_two bit_inj (by rw [l]; push_cast; linarith)
    have c := (key B _ _ _ (any fun _ => True).1.counts).2 (2 * 2 ^ 64) 65
    have w : Core.work (2 * 2 ^ 64 : ℕ) (2 * 2 ^ 64 : ℕ) (2 * 2 ^ 64 + 2 * (2 * 2 ^ 64) + 1 : ℕ) ≤ (5 * 2 ^ 64) ^ 2 := by
      have : √((2 * 2 ^ 64 + 2 * (2 * 2 ^ 64) + 1 : ℕ) : ℝ) ≤ 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
      rw [Core.work, Real.sqrt_mul_self (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by push_cast at *; linarith) 2
    have r : √(chance L E () (finder L B h all (2 * 2 ^ 64) 65) (· ≠ none)) ≤ 5 / 2 ^ 16 := Real.sqrt_le_iff.2 ⟨by positivity,
      c.trans ((mul_le_mul w e ENNReal.toReal_nonneg (by positivity)).trans (by norm_num))⟩
    have t := mul_le_mul (show 2 + Real.log (2 * 2 ^ 64 : ℕ) ≤ 48 by rw [l]; linarith) r (Real.sqrt_nonneg _) (by norm_num)
    exact ⟨t.trans (by norm_num), fun P => (any P).2.2.trans (t.trans (by norm_num))⟩
  · have v (b) : E.law ((sparse X b).run (Attacker.shadow ⟨Wit.one 1, Wit.first 1, fun _ => .ask x .ret⟩) ()) = coin.map (b && ·) := by
      have : (sparse X b).run (Attacker.shadow ⟨Wit.one 1, Wit.first 1, fun _ => .ask x .ret⟩) () = .ask x fun v => .ret (b && v) := rfl
      rw [this, Env.law_random]
      simp [lazy, PMF.map, Function.comp_def]
    refine (congrArg₂ (|· - ·|) (congrArg (pr · (· = true)) (v false)) (congrArg (pr · (· = true)) (v true))).trans ?_
    rw [show coin.map (true && ·) = coin from PMF.map_id _, show coin.map (false && ·) = .pure false from PMF.map_const .., Textbook.pr_true,
      Textbook.pr_true]
    simp [ε]
theorem unrolled : Unrolled := by
  unfold Unrolled
  intro A B
  have a := Real.log_two_gt_d9; have b := Real.log_two_lt_d9
  have l (k : ℕ) : Real.log (2 ^ k : ℕ) = k * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow]; rfl
  have l₆ : Real.log (64 : ℕ) = 6 * Real.log 2 := by exact_mod_cast l 6
  have l₇ : Real.log (128 : ℕ) = 7 * Real.log 2 := by exact_mod_cast l 7
  obtain ⟨H, -, g, f, -⟩ := needsXor 5 (by rw [l₆]; push_cast; linarith)
  obtain ⟨F, -, t⟩ := anyGroup _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ _ _ _ H.1 (ZMod 2) (fun _ b => if b then 1 else 0) _ 5 (·.2 = true) H.2.1
    xor_two bit_inj (by rw [l₇]; push_cast; linarith)
  refine ⟨⟨F, H.2.1, by rw [l₇]; push_cast; linarith⟩, xor_two, f.trans_lt (by nlinarith [Real.pi_lt_d2, Real.pi_pos]), ?_⟩
  replace t : 1 ≤ (2 + 7 * Real.log 2) * √(found flip B 128 5 none) := l₇ ▸ g.ge.trans t
  by_contra u
  have : √(found flip B 128 5 none) ≤ 145 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  nlinarith [Real.sqrt_nonneg (found flip B 128 5 none)]
theorem passes : Passes := by
  unfold Passes
  intro R L A
  have pw : Law.Pointwise id (Sum.elim id fun _ => true) 1 L.host :=
    fun x s u => ⟨.ask (.inl x) fun _ => .ret (), ⟨u, one_pos, fun _ => trivial⟩, rfl⟩
  have F : Puncture.Fits L (.fixed fun _ => ()) A id id id 1 0 0 1 :=
    ⟨⟨Wit.mass_first (by norm_num), fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, pw, Lifting.tabled_fixed _ _⟩
  refine ⟨F, ⟨pw, fun _ _ _ => rfl⟩, fun N => ⟨fun u => ?_, fun u => messages _ _ _ _ _ _ _ _ L _ () A _ _ _ _ _ _ _ F _ 0 0 _ N
    ⟨pw, fun _ _ _ => rfl⟩ (by rintro ((_ | _) | y) <;> simp) ⟨Nat.zero_le _, fun _ => ⟨u, fun _ => trivial⟩⟩⟩⟩
  obtain ⟨j, hj⟩ := (grid 0 0).support_nonempty
  have := u j hj
  simp [damp, after, L, A, Tree.skel, Law.Calls] at this
  exact this
theorem needsSame : NeedsSame := by
  unfold NeedsSame
  intro L h no A
  refine ⟨⟨⟨Wit.mass_first (by norm_num), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, nofun, tabled_still fun x => x.elim⟩, nofun, xor_two,
    (apart_eq (x := fun c => if c then 1 else 0) fun c s => by cases c <;> simp [A, Attacker.shadow, Tree.shadow, fixed, flip]).trans (by simp), ?_⟩
  have : aside L.ν ((finder L A h no 0 0).shadow ()) = .draw (grid 0 0) fun _ => .draw flip.ω fun _ => .ret none := rfl
  rw [chance, this]
  simp [pr, Env.law, lawWith, Env.closed, Env.fixed]
theorem more : More := ⟨cell, sparse_holds, unrolled, passes, needsSame⟩
end Vrf.Qrom.Damp.Witness
