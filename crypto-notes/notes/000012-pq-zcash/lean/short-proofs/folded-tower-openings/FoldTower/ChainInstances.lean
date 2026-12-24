import FoldTower.TowerCompleteness
import FoldTower.SamplesStrataCells
import FoldTower.ParameterRowsHold
import FoldTower.InstanceTowerDefinitions
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

section Equal
variable {V : Type} [AddCommGroup V] [Module F V]
theorem equal_rows (P : V) : ∀ {h : ℕ} (y : Fin h → F), foldAll true y (fun _ => P) = P
  | 0, _ => rfl
  | _ + 1, y => by
    rw [foldAll, show fold true (y 0) (fun _ => P) = fun _ => P from by
      funext b; simp [fold, slope, lo, hi], equal_rows]

theorem foldAll_last : ∀ {r : ℕ} (y : Fin (r + 1) → F) (f : Tab (r + 1) V), foldAll true y f =
    (1 - y (Fin.last r)) • foldAll true (Fin.init y) (fun b => f (Fin.snoc b false)) +
      y (Fin.last r) • foldAll true (Fin.init y) fun b => f (Fin.snoc b true)
  | 0, y, f => by
    have e : ∀ c : Bool, (Fin.snoc ![] c : Fin 1 → Bool) = Fin.cons c ![] := fun c => by
      funext i; fin_cases i; rfl
    simp only [foldAll, fold, slope, lo, hi, e, ite_true, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    show _ = (1 - y 0) • _ + y 0 • _
    module
  | r + 1, y, f => by
    have e : ∀ c : Bool, (fun b : Fin r → Bool => fold true (y 0) f (Fin.snoc b c)) =
        fold true (y 0) fun b => f (Fin.snoc b c) := fun c => by
      funext b; simp [fold, slope, lo, hi, Fin.cons_snoc_eq_snoc_cons]
    rw [foldAll, foldAll_last, e, e]; rfl

/-- A masked table folds to the line from the fold of its lower half to `P`. -/
theorem masked_fold {r : ℕ} (y : Fin (r + 1) → F) {f : Tab (r + 1) V} {P : V}
    (h : ∀ b : Fin (r + 1) → Bool, b (Fin.last r) = true → f b = P) : foldAll true y f =
    (1 - y (Fin.last r)) • foldAll true (Fin.init y) (fun b => f (Fin.snoc b false)) + y (Fin.last r) • P := by
  rw [foldAll_last, show (fun b : Fin r → Bool => f (Fin.snoc b true)) = fun _ => P from
    funext fun b => h _ (by simp), equal_rows]
end Equal

theorem weights_exist {R T : Type} [AddCommGroup R] [Module F R] [AddCommGroup T] [Module F T]
    {lay : R →ₗ[F] T} (h : Function.Injective lay) : ∃ wt, Extends (F := F) lay wt := by
  obtain ⟨inv, hi⟩ := lay.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  refine ⟨fun φ => if h : ∃ w : Dual F R, φ.2 = w then h.choose.comp inv else 0, fun _ w g => ?_⟩
  have e : ∃ w' : Dual F R, (w : R → F) = w' := ⟨w, rfl⟩
  simp only [dite_eq_left e, LinearMap.comp_apply]
  rw [← congrFun e.choose_spec, show inv (lay g) = g from LinearMap.congr_fun hi g]

theorem hand_exists (c : Code B F) {h k : ℕ} {S : Finset (Fin h → Bool)} (hk : #S * c.k = k) :
    ∃ lay : (Fin k → F) →ₗ[F] Tab h c.Row, Function.Injective lay ∧
      ∀ f, c.InFormat (absent B S) f ↔ ∃ g, lay g = f := by
  let e : S × Fin c.k ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hk)
  refine ⟨⟨⟨fun g b I => if hb : b ∈ S then g (e (⟨b, hb⟩, I)) else 0, fun g g' => ?_⟩, fun a g => ?_⟩,
    fun g g' h => funext fun i => ?_, fun f => ⟨fun hf => ⟨fun i => f (e.symm i).1 (e.symm i).2, ?_⟩, ?_⟩⟩
  · funext b I; by_cases hb : b ∈ S <;> simp [hb]
  · funext b I; by_cases hb : b ∈ S <;> simp [hb]
  · simpa using congrFun (congrFun h (e.symm i).1) (e.symm i).2
  · funext b I
    by_cases hb : b ∈ S
    · simp [hb]
    · simpa [hb] using (hf I b hb).symm
  · rintro ⟨g, rfl⟩ I b hb; simp [hb]

theorem merger_exists {I : Type} [Fintype I] (lag : Bool) {m : ℕ}
    (h : if lag then m = 1 else Fintype.card I ≤ m) :
    ∃ M : Merger F I, M.m = m ∧ M.Built lag ∧ Merge M.cf M.m := by
  cases lag
  · let d : I → ℕ := fun i => Fintype.equivFin I i + 1
    have h1 : d.Injective := fun i j e => (Fintype.equivFin I).injective (Fin.ext (Nat.succ_injective e))
    have h2 : ∀ i, d i ≤ m := fun i => le_trans (Fintype.equivFin I i).2 h
    exact ⟨⟨F, fun γ i => γ ^ d i, m⟩, rfl, ⟨d, h1, fun i => ⟨Nat.succ_pos _, h2 i⟩, rfl⟩,
      merge_powers h1 (fun _ => Nat.succ_pos _) h2⟩
  · exact ⟨⟨I → F, id, 1⟩, Eq.symm h, rfl, merge_uniform⟩

theorem level_exists [Fintype B] {x : Row} (h : x.Holds) (hq : Fintype.card F = x.q)
    (hn : x.n ≤ Fintype.card B) (lag coded : Bool)
    (hc : coded = true → x.R + 2 ≤ x.l ∧ x.tau + 3 ≤ x.q ∧ x.tau ≠ 0)
    (W : ∀ r, Submodule B (Tab (r + 1) F)) :
    ∃ lv : Level B F, x.Matches lv ∧ lv.Built lag coded x ∧ lv.W = W lv.r ∧ lv.OK := by
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := h.1
  obtain ⟨Dom, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset B)) hn
  obtain ⟨idx, hi⟩ := idx_exists f5
  let c : Code B F := ⟨Dom, x.k, x.l - x.R, fun I => basisMonomials B I,
    fun I => by simp,
    (basisMonomials B).linearIndependent.comp _ Fin.val_injective, cellsOf idx, cellsOf_inj hi, lag, f3,
    hD ▸ f4⟩
  obtain ⟨dec, hd⟩ := c.decoder_exists
  have key : ∀ τ (z : c.Pts τ (x.R - 1 + 1) → c.Pts τ (x.R - 1 + 1)),
      c.Kills z (((x.R - 1 + c.ν : ℕ) / Fintype.card F) ^ x.tau) → (x.tau = 0 → τ = 0) →
      let lv : Level B F := ⟨c, x.R - 1, τ, x.t, x.a, x.j, x.way, W _, _, z, _, id, dec, fun _ _ _ _ _ _ _ => 0⟩
      x.Matches lv ∧ lv.OK := by
    intro τ z hz h0 lv
    have m : x.Matches lv := ⟨hq, Nat.sub_add_cancel f1, by show x.R - 1 + 1 + (x.l - x.R) = _; omega,
      hD, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨m, Row.level_ok h m (spread_uniform _) hd ?_⟩
    unfold Row.tau at hz h0
    generalize x.wn = wn at hz h0
    cases wn
    exacts [hz, h0 rfl, h0 rfl]
  cases coded
  · obtain ⟨m, ok⟩ := key x.tau id c.kills_uniform id
    exact ⟨_, m, ⟨rfl, rfl, ⟨idx, rfl⟩, Function.bijective_id, Equiv.refl _, rfl⟩, rfl, ok⟩
  · obtain ⟨c1, c2, c3⟩ := hc rfl
    obtain ⟨xs⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (x.tau + 3)) (β := F)
      (by simpa [hq] using c2)
    have n0 : 0 < x.l - x.R := by omega
    have n1 : 1 < x.l - x.R := by omega
    obtain ⟨m, ok⟩ := key (x.tau + 3) _ (c.kills_coded ⟨0, n0⟩ ⟨1, n1⟩ xs.injective) fun e => (c3 e).elim
    exact ⟨_, m, ⟨rfl, rfl, ⟨idx, rfl⟩, Function.bijective_id, Equiv.refl _, ⟨0, n0⟩, ⟨1, n1⟩, xs,
      by simp, xs.injective, rfl⟩, rfl, ok⟩

def linked (lag : Bool) : Row → List Row → Bool
  | x, [] => decide (x.Lp = 1)
  | x, x' :: xs => decide (x.Lp = (match x'.wn with | .count .. => x'.J | _ => 1) ∧ x'.k ∣ x.k ∧
      x.k / x'.k ≤ 2 ^ x'.R ∧ x'.lq = x.lq ∧ x'.n ≤ 2 ^ 32 ∧
      if lag then x'.m = 1 else x'.t + x'.tau + 1 ≤ x'.m) && linked lag x' xs

theorem tower_exists [Fintype B] (hB : Fintype.card B = 2 ^ 32) (lag : Bool) (xs : List Row) :
    ∀ (x : Row) (lv : Level B F), x.Matches lv → (∀ x ∈ xs, x.Holds) → linked lag x xs = true →
      (if lag then x.m = 1 else lv.t + lv.τ + 1 ≤ x.m) →
      ∃ T : Tower lv, T.Matches x xs ∧ T.Built lag xs ∧ T.OK ∧ T.Fits := by
  have hM : ∀ (x : Row) (lv : Level B F) e, e ≤ 1 → (if lag then x.m = 1 else lv.t + lv.τ + 1 ≤ x.m) →
      ∃ M : Merger F (lv.Eqs e), M.m = x.m ∧ M.Built lag ∧ Merge M.cf M.m := fun x lv e he h =>
    merger_exists lag (by cases lag <;> simp at h ⊢ <;> omega)
  induction xs with
  | nil =>
    intro x lv m _ hl hm
    obtain ⟨M, m1, m2, m3⟩ := hM x lv 0 (by simp) hm
    obtain ⟨wt, hw⟩ := weights_exist lv.inj
    exact ⟨.clear M lag lv.ν lv.cells wt, ⟨m1, of_decide_eq_true hl, rfl⟩, ⟨m2, rfl⟩, ⟨m3, hw⟩, hw⟩
  | cons x' xs ih =>
    intro x lv m hH hl hm
    simp only [linked, Bool.and_eq_true] at hl
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := of_decide_eq_true hl.1
    have h' := hH x' (by simp)
    have : ∀ r, ∃ S : Finset (Fin (r + 1) → Bool), r + 1 = x'.R → #S = x.k / x'.k := fun r => by
      by_cases e : r + 1 = x'.R
      · obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (r + 1) → Bool)))
          (n := x.k / x'.k) (by simpa [e] using l3)
        exact ⟨S, fun _ => hS⟩
      · exact ⟨∅, fun h => (e h).elim⟩
    choose S hS using this
    obtain ⟨lv', m', b', w', ok'⟩ := level_exists (B := B) (F := F) h' (by rw [m.1, Row.q, Row.q, l4])
      (hB ▸ l5) lag false (by simp) fun r => absent B (S r)
    obtain ⟨T, t1, t2, t3, t4⟩ := ih x' lv' m' (fun y hy => hH y (by simp [hy])) hl.2 (by
      rw [b'.2.1, m'.2.2.2.2.2.1]; exact l6)
    obtain ⟨M, m1, m2, m3⟩ := hM x lv (if 1 < lv'.L then 1 else 0) (by split <;> simp) hm
    obtain ⟨lay, y1, y2⟩ := hand_exists lv'.toCode (S := S lv'.r) (k := lv.k) (by
      rw [hS _ m'.2.1, m'.2.2.2.2.1, m.2.2.2.2.1, Nat.div_mul_cancel l2])
    obtain ⟨wt, hw⟩ := weights_exist y1
    rw [← w'] at y2
    exact ⟨.step lv' M lay wt T, ⟨m1, l1.trans (Row.level_bits h' m').2.2.2.2.2.symm, m', t1⟩,
      ⟨m2, b', ⟨_, w'⟩, t2⟩, ⟨ok', m3, y1, y2, hw, t3⟩, fun g => (y2 _).2 ⟨g, rfl⟩, hw, t4⟩

/-! ## Sums of labels -/
section Total
variable {O O' : Type}
lemma total_mono {π : Proto O} : ∀ {e e' : ℝ}, e ≤ e' → π.Total e → π.Total e' := by
  induction π with
  | done o => exact fun h h' => le_trans h' h
  | send _ _ ih => exact fun h h' m => ih m h (h' m)
  | coin _ _ _ ih => exact fun h h' => ⟨h'.1.trans h, fun c => ih c (by linarith) (h'.2 c)⟩
lemma total_bind {π : Proto O} {f : O → Proto O'} {e' : ℝ≥0} (hf : ∀ o, (f o).Total e') :
    ∀ {e : ℝ}, π.Total e → (π.bind f).Total (e + e') := by
  induction π with
  | done o => exact fun h => total_mono (le_add_of_nonneg_left h) (hf o)
  | send _ _ ih => exact fun h m => ih m (h m)
  | coin _ _ _ ih => exact fun h => ⟨h.1.trans (le_add_of_nonneg_right e'.2),
      fun c => total_mono (by linarith) (ih c (h.2 c))⟩
lemma total_map {π : Proto O} {f : O → O'} {e : ℝ} (h : π.Total e) :
    (π.bind fun o => .done (f o)).Total e := by
  simpa using total_bind (f := fun o => .done (f o)) (e' := 0) (fun _ => le_rfl) h
lemma total_coin {Ch : Type} [Fintype Ch] {next : Ch → Proto O} {ε e : ℝ≥0} (h : ∀ c, (next c).Total e) :
    (Proto.coin ε Ch next).Total (ε + e : ℝ≥0) :=
  ⟨by simp, fun c => by simpa using h c⟩

variable {V : Type} [AddCommGroup V] [Module F V] {τ : ℕ} {lag : Bool} {e ε : ℝ≥0}
lemma round_total {h : ℕ} {K : Dual F (Tab h V) → F → Inner F V τ h}
    (hK : ∀ w cl z v, ((K w cl).run ε z v).Total (h * (e + ε) : ℝ≥0)) (s w cl z v) :
    ((Inner.round lag e s w cl K).run ε z v).Total ((h + 1 : ℕ) * (e + ε) : ℝ≥0) := fun _ =>
  total_mono (le_of_eq (by push_cast; ring)) (total_coin fun _ => total_map (hK _ _ _ _))
lemma rounds_total {n : ℕ} : ∀ (h : ℕ) (w : Dual F (Tab h V)) cl z v,
    ((Inner.rounds (τ := τ) lag e n h w cl).run ε z v).Total (h * (e + ε) : ℝ≥0)
  | 0, _, _, _, _ => NNReal.coe_nonneg _
  | h + 1, w, cl, z, v => fun s => round_total (rounds_total h) s w cl z v

theorem Level.proto_total {lv : Level B F} {St : Type} {π : lv.Commit → St → Inner F lv.Row lv.τ (lv.r + 1)}
    {next : lv.Hand → Proto (Outcome Unit lv.Row)} {e e' : ℝ≥0}
    (h : ∀ cm st z v, ((π cm st).run lv.ε z v).Total e) (h' : ∀ p, (next p).Total e') :
    (lv.proto π next).Total (lv.η + (e + e') : ℝ≥0) := fun _ =>
  total_coin fun _ _ => total_bind (fun _ => total_map (h' _)) (h _ _ _ _)

theorem Tower.after_total {lv : Level B F} (T : Tower lv) : ∀ x xs, T.Matches x xs →
    ∀ p, (T.after p).Total T.err := by
  induction T with
  | other next => intro x xs h; cases xs <;> exact h.elim
  | clear M lag N lay wt =>
    intro _ _ _ p g
    exact total_map (total_coin fun c => total_mono (by rw [add_zero]) (rounds_total N _ _ _ _))
  | @step lv lv' M lay wt rest ih =>
    rintro x (_ | ⟨x', xs⟩) h p
    · exact h.elim
    refine total_map (Level.proto_total (fun cm _ z v => ?_) (ih _ _ h.2.2.2))
    unfold Level.extra
    split
    · exact total_coin fun ζ u => total_coin fun c => round_total (rounds_total _) _ _ _ _ _
    · exact total_mono (NNReal.coe_le_coe.2 le_add_self)
        (total_coin fun c => round_total (rounds_total _) _ _ _ _ _)
end Total

def Row.Small (x : Row) : Prop :=
  x.gp + 110 ≤ x.target ∧ x.gf + 110 ≤ x.target ∧ x.gl + 110 ≤ x.target ∧ x.roots = 2 ∧ x.l ≤ 30
instance (x : Row) : Decidable x.Small := by unfold Row.Small; infer_instance

lemma Bits.small {x : ℝ≥0} {g N b : ℕ} (h : Bits x g N) (hb : 100 * b ≤ N) (hg : g + 110 ≤ b) :
    x ≤ 1 / 2 ^ 110 := by
  have h1 := (div_le_iff₀ (by positivity)).1 (h.target hb)
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two hg

lemma Row.labels {x : Row} {lv : Level B F} (h : x.Holds) (s : x.Small) (m : x.Matches lv) :
    lv.η ≤ 1 / 2 ^ 110 ∧ (lv.r + 1 : ℕ) * (lv.L * (2 / Fintype.card F) + lv.ε) ≤ 30 * (1 / 2 ^ 110) ∧
    zetaErr (Fintype.card F) lv.k x.Lp ≤ 1 / 2 ^ 110 ∧
    ptsErr (Fintype.card F) lv.n lv.A lv.t x.Lp x.m ≤ 1 / 2 ^ 110 ∧
    (lv.ν * (2 / Fintype.card F) : ℝ≥0) ≤ 30 * (1 / 2 ^ 110) := by
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := Row.level_bits h m
  obtain ⟨-, -, -, -, -, -, t1, t2, t3, t4⟩ := h
  obtain ⟨s1, s2, s3, s4, s5⟩ := s
  have := m.2.2.1
  rw [s4] at b2
  exact ⟨b1.small t1 s2, mul_le_mul' (by exact_mod_cast (by omega : lv.r + 1 ≤ 30)) (b2.small t2 s2),
    b3.small t3 (by omega), b4.small t4 s1,
    mul_le_mul' (by exact_mod_cast (by omega : lv.ν ≤ 30)) (b5.small le_rfl s3)⟩

theorem Tower.err_le {lv : Level B F} (T : Tower lv) : ∀ x xs, x.Matches lv → T.Matches x xs →
    (∀ y ∈ x :: xs, y.Holds ∧ y.Small) → T.err ≤ (33 * xs.length + 31) * (1 / 2 ^ 110) := by
  induction T with
  | other next => intro x xs _ h; cases xs <;> exact h.elim
  | clear M lag N lay wt =>
    rintro x (_ | _) m h hs
    swap; · exact h.elim
    obtain ⟨-, -, -, b4, b5⟩ := Row.labels (hs x (by simp)).1 (hs x (by simp)).2 m
    rw [h.2.1, ← h.1] at b4
    rw [← h.2.2] at b5
    exact (add_le_add b4 b5).trans (le_of_eq (by simp; ring))
  | @step lv lv' M lay wt rest ih =>
    rintro x (_ | ⟨x', xs⟩) m h hs
    · exact h.elim
    obtain ⟨-, -, b3, b4, -⟩ := Row.labels (hs x (by simp)).1 (hs x (by simp)).2 m
    obtain ⟨b1, b2, -⟩ := Row.labels (hs x' (by simp)).1 (hs x' (by simp)).2 h.2.2.1
    rw [h.2.1] at b3 b4
    rw [← h.1] at b4
    refine (add_le_add b1 (add_le_add (add_le_add b3 (add_le_add b4 b2))
      (ih x' xs h.2.2.1 h.2.2.2 fun y hy => hs y (List.mem_cons_of_mem _ hy)))).trans (le_of_eq ?_)
    rw [List.length_cons]; push_cast; ring

def Chain.good (c : Chain) (lq : ℕ) : Bool := match c.rows with
  | [] => false
  | x :: xs => linked c.lag x xs && decide (x.lq = lq ∧ x.n ≤ 2 ^ 32 ∧ xs.length ≤ 4 ∧ (∀ y ∈ x :: xs, y.Small) ∧
      (c.top = true → x.R + 2 ≤ x.l ∧ x.tau + 3 ≤ x.q ∧ x.tau ≠ 0) ∧
      if c.lag then x.m = 1 else x.t + (x.tau + if c.top then 3 else 0) + 1 ≤ x.m)

theorem Chain.realised [Fintype B] (hB : Fintype.card B = 2 ^ 32) {lq : ℕ} (hF : Fintype.card F = 2 ^ lq)
    {c : Chain} (hg : c.good lq = true) (hH : ∀ x ∈ c.rows, x.Holds) : c.Realised B F := by
  unfold Chain.good at hg
  rcases e : c.rows with _ | ⟨x, xs⟩ <;> rw [e] at hg hH
  · cases hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := of_decide_eq_true hg.2
  have hx := hH x (by simp)
  obtain ⟨lv, m, b, w, ok⟩ := level_exists (B := B) (F := F) hx (by rw [hF, Row.q, g1]) (hB ▸ g2) c.lag c.top g5
    fun r => if c.top then masked B F r else overB B F r
  obtain ⟨T, t1, t2, t3, t4⟩ := tower_exists hB c.lag xs x lv m (fun y hy => hH y (by simp [hy])) hg.1
    (by rw [b.2.1, m.2.2.2.2.2.1]; exact g6)
  have tot : (lv.proto (fun cm st => (lv.plain cm st).times lv.L) T.after).Total (1 / 2 ^ 100) := by
    obtain ⟨b1, b2, -⟩ := Row.labels hx (g4 x (by simp)) m
    have b3 := T.err_le x xs m t1 fun y hy => ⟨hH y hy, g4 y hy⟩
    refine total_mono ?_ (Level.proto_total (e := (lv.r + 1 : ℕ) * (lv.L * (2 / Fintype.card F) + lv.ε))
      (fun cm st z v => ?_) (T.after_total x xs t1))
    swap
    · have := round_total (lag := lv.lag) (rounds_total (n := 0) (lag := lv.lag) (ε := lv.ε)
        (e := lv.L * (2 / Fintype.card F)) lv.r) cm.s st.1 st.2 z v
      simp only [Level.plain, Inner.round, Inner.times, Inner.rounds_times]
      exact this
    · refine (NNReal.coe_le_coe.2 (add_le_add b1 (add_le_add b2 b3))).trans ?_
      have : (xs.length : ℝ) ≤ 4 := by exact_mod_cast g3
      push_cast
      linarith
  obtain ⟨Λ, l1, l2⟩ := main ok
  have d := l2 T _ lv.plain (fun hd f => hd.2.1 f = hd.2.2) t3 (fun _ _ _ => rfl)
    fun cm st f _ hf => Inner.round_sound (Inner.rounds_sound _) hf
  refine ⟨x, xs, e, lv, T, m, b, w, t1, t2, ok, t3, t4, tot,
    ⟨Λ, fun cm => (l1 cm).1, d, Proto.failure_le d.knowledge tot⟩, fun f w hf => Level.level_complete hf (w, w f)
      (fun cm _ _ hs => lv.honest_times _ _ _ ?_) (T.after_complete t4)⟩
  unfold Level.plain
  rw [hs]
  exact lv.round_honest (lv.rounds_honest _) _ _ _

theorem chains_realised [Fintype B] (hB : Fintype.card B = 2 ^ 32) {c : Chain} (hc : c ∈ chains)
    (hF : Fintype.card F = 2 ^ (if c.lag then 128 else 192)) : c.Realised B F := by
  refine Chain.realised hB hF (List.all_eq_true.1
    (by decide +kernel : chains.all (fun c => c.good (if c.lag then 128 else 192)) = true) c hc) ?_
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
  exact fun x hx => rows_hold.2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

/-- The nine chains list the 31 rows, in order. -/
theorem chains_cover : chains.length = 9 ∧ chains.flatMap Chain.rows = rows := ⟨rfl, rfl⟩

theorem mixed_realised [Fintype B] (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card F = 2 ^ 192) :
    mixed.Realised B F :=
  Chain.realised hB hF (by decide +kernel)
    (Row.sound_all (ths := [[], [1, 1, 1, 18 * 2 ^ 40], []]) (by decide) (by decide +kernel))

theorem fields_exist {n : ℕ} (h0 : n ≠ 0) (h : 32 ∣ n) : ∃ (B F : Type) (_ : Field B) (_ : Field F)
    (_ : Algebra B F) (_ : Fintype B) (_ : Fintype F), Fintype.card B = 2 ^ 32 ∧ Fintype.card F = 2 ^ n := by
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := GaloisField 2 32)
    (L := GaloisField 2 n) (by rwa [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 h0])
  refine ⟨GaloisField 2 32, GaloisField 2 n, inferInstance, inferInstance, φ.toAlgebra,
    Fintype.ofFinite _, Fintype.ofFinite _, ?_, ?_⟩ <;> rw [Fintype.card_eq_nat_card]
  exacts [GaloisField.card 2 32 (by norm_num), GaloisField.card 2 n h0]

theorem chains_closed : ∀ c ∈ mixed :: chains, ∃ (B F : Type) (_ : Field B) (_ : Field F) (_ : Algebra B F)
    (_ : Fintype F), Nat.card B = 2 ^ 32 ∧ c.Realised B F := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · obtain ⟨B, F, _, _, _, _, _, h1, h2⟩ := fields_exist (n := 192) (by norm_num) (by norm_num)
    exact ⟨B, F, _, _, _, _, Nat.card_eq_fintype_card.trans h1, mixed_realised h1 h2⟩
  · obtain ⟨B, F, _, _, _, _, _, h1, h2⟩ := fields_exist (n := if c.lag then 128 else 192)
      (by split <;> norm_num) (by split <;> norm_num)
    exact ⟨B, F, _, _, _, _, Nat.card_eq_fintype_card.trans h1, chains_realised h1 hc h2⟩
end FoldTowerTests
