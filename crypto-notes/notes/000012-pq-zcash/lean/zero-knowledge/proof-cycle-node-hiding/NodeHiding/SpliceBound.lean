import NodeHiding.PlaysOfOneShape
import NodeHiding.ByteGameHops
/-! The byte-game bound for splices on 𝒢₂ -/
open Classical
noncomputable section
namespace NodeHiding
open PrunedLedger Hide KeyedHops
open scoped BigOperators
variable {N Z U : ℕ} {b : Bool} {H : Hash ℕ} (P : Params) (S : Scheme ℕ)

theorem sideHalting_false (z s) (A : Adv2 U) : ∀ R, sideHalting P False id z s A R = side2 P s A R := by
  induction A <;> intro R <;> simp only [sideHalting, side2, false_and, if_false, id, *]

theorem sideHalting_keeps {hl o z s} (A : Adv2 U) : ∀ R g, A.Keeps Past.Admitted s g → (sideHalting P hl o z s A R).EarlyOpen g := by
  induction A with
  | out => exact fun _ _ => id
  | ask c k ih | look k ih => exact fun R g h v => ih v R g (h v)
  | boxV _ _ _ _ ih | boxS _ _ _ _ ih => exact ih
  | move m k ih =>
    refine fun R g h B => askCm_all (p := (·.EarlyOpen g)) (fun _ _ => id) _ fun c => ?_
    split_ifs
    exacts [trivial, ⟨h.1, fun r => ih r _ _ (h.2 r)⟩, trivial]

theorem r_cm {Rl} [Cl Rl] (rs) (h : Hon U T) (B) : ∀ l (k : Fin 3 → _ → PrunedLedger.Adv U),
    (∀ cm, R2 H Rl fun i => gameT' P S rs (k i cm) h B) → R2 H Rl fun i => gameT' P S rs (askCm l (k i)) h B
  | [], _, g => g _
  | x :: l, k, g => p_ask _ _ (fun i κ => gameT' P S rs (.ask (.cm, [κ, x.ψ, x.v]) fun v =>
      askCm l fun cm => k i fun y => if y = x then v else cm y) h B) fun κ => p_ask _ _ (fun i v =>
      gameT' P S rs (askCm l fun cm => k i fun y => if y = x then v else cm y) h B) fun v =>
        r_cm rs h B l (fun i cm => k i fun y => if y = x then v else cm y) fun _ => g _

theorem r_side (rs s) (A : Adv2 U) : ∀ R h B, R2 H (R1 N Z b) fun i =>
    gameT' P S rs (sideHalting P (![True, False, True] i) (![id, id, fun _ => false] i) (![b, b, true] i) s A R) h B := by
  have o : ∀ (a : Bool) (h : Hon U T) B, R2 H (R1 N Z b) fun i =>
      gameT' P S rs (.out ((![id, id, fun _ => false] : Fin 3 → Bool → Bool) i a)) h B :=
    fun a h B σ L D X => le_add_of_nonneg_right (wt_nn _)
  induction A with
  | out a => exact fun _ => o a
  | ask c k ih => intro R h B; simp only [sideHalting, gameT']; exact p_ask _ _ _ fun v => ih v R h B
  | boxV x w D k ih => intro R h B; simp only [sideHalting, gameT']; exact p_all _ _ fun v => ih R h _
  | boxS x w D k ih => intro R h B; simp only [sideHalting, gameT']; exact p_all _ _ fun v => ih R h _
  | look k ih => exact fun R h B => ih B R h B
  | move m k ih =>
    intro R h B
    simp only [sideHalting, gameT']
    refine r_cm P S rs h B _ _ fun cm => ?_
    by_cases c : Agree P R cm m ∧ ∃ ch ∈ chains m, ∃ x ∈ forms ch, R.Splice cm x.2
    · intro σ L D X
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (wt_nn _))
      beta_reduce
      rw [if_pos ⟨trivial, c⟩, if_pos ⟨trivial, c⟩]
      simp [gameT', gameOne, T1.named, G1.wt, good]
    · simp only [c, and_false, if_false]
      by_cases e : (∀ t, ∀ N ∈ R.names t m, (R.note t N).isSome) ∧
          R.verdict P false cm m = R.verdict P true cm m ∧ R.Fair P B cm m
      · simp only [if_pos e, gameT']; exact p_move P S rs h B _ _ fun r => ih _ _ _ _
      · simp only [if_neg e]; exact o _ _ _

theorem wt_three (A : Adv2 U) (s) : (gameG P S H Z (orSplice P A s b)).wt N (good b)
    ≤ ((gameOne H (play' P S (A.side P s)) .init [] []).named Z []).wt N (good b) + idealSplice P S N H Z A s := by
  have := p_each (Rl := R1 N Z b) (H := H) (fun a => (p_shw (sigKey .h (.atom (2 * a)))).2) (List.range U) _
    (fun rs => r_side P S rs s A ⟨[], [], [], [], [], []⟩ ⟨[], [], []⟩ ⟨[], []⟩) .init [] [] []
  rw [idealSplice, gameG, gameG, (once_same (H := H) _ _ _ met0).1, (once_same (H := H) _ _ _ met0).1, Adv2.side,
    ← sideHalting_false P b]
  exact this

theorem r_zero (rs s z) (A : Adv2 U) : ∀ R h B, R2 H (R0 N Z) fun _ =>
    gameT' P S rs (sideHalting P False (fun _ => false) z s A R) h B := by
  induction A with
  | out a => exact fun _ _ _ _ _ _ _ => rfl
  | ask c k ih => intro R h B; simp only [sideHalting, gameT']; exact p_ask _ _ (fun _ => _) fun v => ih v R h B
  | boxV x w D k ih => intro R h B; simp only [sideHalting, gameT']; exact p_all _ (fun _ => _) fun v => ih R h _
  | boxS x w D k ih => intro R h B; simp only [sideHalting, gameT']; exact p_all _ (fun _ => _) fun v => ih R h _
  | look k ih => exact fun R h B => ih B R h B
  | move m k ih =>
    intro R h B
    simp only [sideHalting, gameT', false_and, if_false]
    refine r_cm P S rs h B _ (fun _ => _) fun cm => ?_
    split_ifs
    · simp only [gameT']; exact p_move P S rs h B _ (fun _ => _) fun r => ih _ _ _ _
    · exact fun _ _ _ _ => rfl

theorem sideHalting_clean {o z s} (A : Adv2 U) : ∀ R, Clean A R → sideHalting P True o z s A R = sideHalting P False o z s A R := by
  induction A with
  | out a => intros; rfl
  | move m k ih =>
    intro R c
    simp only [sideHalting, fun cm => eq_false (c.1 cm), fun r => ih r _ (c.2 r), and_false]
  | _ => intro R c; exact c.elim

theorem clean_zero (A : Adv2 U) (c : Clean A ⟨[], [], [], [], [], []⟩) (s) : idealSplice P S N H Z A s = 0 := by
  rw [idealSplice, gameG, (once_same (H := H) _ _ _ met0).1, sideHalting_clean P A _ c]
  exact p_each (Rl := R0 N Z) (H := H) (fun a => (p_shw (sigKey .h (.atom (2 * a)))).2) (List.range U) (fun _ => _)
    (fun rs => r_zero P S rs s true A ⟨[], [], [], [], [], []⟩ ⟨[], [], []⟩ ⟨[], []⟩) .init [] [] []

theorem one_hop (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (A : PrunedLedger.Adv U) (k : A.EarlyOpen ⟨[], [], [], false⟩) {Q e e'}
    (h0 : 0 ≤ e) (o : One P S N H A b Q Z e e') :
    (𝔼 ρ : Nm Z → Fin N, KeyedHops.ind (gameR P S (envR S (om H fun i => ρ ((tbl Z).atom i))) A ⟨[], [], []⟩ ⟨[], []⟩ = b))
      ≤ (gameG P S H Z A).wt N (good b) + Z * (e + e' + 3 * Q / N) := by
  obtain ⟨used, hu, cap, ct, prf, ow⟩ := o
  have d := db_disc H _ fun _ F => UnstoppedGame.early_db (S := S) hP _ k F
  obtain ⟨-, -, o3, o4⟩ := once_same (N := N) (H := H) (b := b) (gameOne H (play' P S A) .init [] []) _ _ (met0 (Z := Z))
  have a := g1_le hN used (keyed_of_disc (once_disc _ _ _ _ _ _ d (fun _ h => h) fun _ h => h) ct)
    (o3 _ (dr_play _ .init [] [] [])) prf ow
  have c : (𝔼 ρ : Nm Z → Fin N, KeyedHops.ind ((play' P S A).run (om H fun i => ρ ((tbl Z).atom i)) = b)) ≤
      KeyedHops.game H (tbl Z).pos N [] _ :=
    Finset.expect_le_expect fun ρ _ => ind_mono fun e => o4 _ nofun (win1_play (ρ := fun c => ρ c) _ .init [] [] []
      ⟨rfl, by simp [St.init], by simp [St.init]⟩ nofun (of_decide_eq_true e) [])
  have st := (gameG_stops _).trans (no_stop hP hN H _ k cap)
  have u := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).2 hu) (show 0 ≤ e + Q / N by positivity)
  have v : (Z * (e + e' + 3 * Q / N) : ℚ) = Z * (e + Q / N) + Z * e' + (2 * Q * Z : ℕ) / N := by push_cast; ring
  simp only [play_eq' hP hS] at c
  simp only [gameG] at *; linarith

theorem two_sides (hP : P.Ok) (hN : 0 < N) (A : Adv2 U) (s) :
    ((gameOne H (play' P S (A.side P s)) .init [] []).named Z []).wt N (good true)
      + ((gameOne H (play' P S (A.side P (!s))) .init [] []).named Z []).wt N (good false) ≤ 1 := by
  obtain ⟨t, w, g⟩ := one_tree' (S := S) (ω := om H fun _ => 0) (N := N) hP (steps' hP) A
  have cl : Closed (τ := Tag) .init := by simp [Closed, St.init]
  have c := fun s b => wt_play (Z := Z) hN _ _ _ _ [] _ iv_init cl (g s b _ (iv_init.fix cl)) []
  have := c s true; have := c (!s) false
  have := t.sides hN w; have := t.sides_eq (N := N) true w; have := t.sides_eq (N := N) false w
  cases s <;> simp only [Bool.not_false, Bool.not_true] at * <;> linarith

variable {Q : ℕ} {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob)
theorem World.drop_halting {hl : Halt U} {s τ ξ E b} (a : Fin Q → St → List Rc × Option Ob) (A) :
    ∀ R h B n, w.run P S hl s τ ξ E (fun q => a q.1 q.2.1) A R h B n = some b →
      gameR P S E (sideHalting P True id b s (w.prog τ a A n) R) h B = b := by
  induction A with
  | out b => intro _ _ _ _ e; exact Option.some.inj e
  | wit x y D k ih => intro _ _ _ _; exact ih _ _ _ _
  | move m o k ih =>
    intro R h B n
    simp only [World.run, World.prog]
    by_cases c0 : w.chk τ m o
    swap; · simp only [c0, false_and, not_false_eq_true, if_true, if_false]; exact Option.some.inj
    simp only [c0, true_and, if_true, sideHalting, gameR, askCm_run]
    generalize cmOf _ _ = cm
    by_cases c1 : Agree P R cm m
    swap
    · rw [if_pos c1, if_neg fun e => c1 e.1, if_neg fun e => c1 ⟨e.1, e.2.1, B, e.2.2⟩]; exact Option.some.inj
    rw [if_neg (not_not.mpr c1)]
    by_cases c3 : ∃ ch ∈ chains m, ∃ x ∈ forms ch, R.Splice cm x.2
    · rw [if_pos (And.intro c1 c3)]; exact fun _ => rfl
    by_cases c2 : ∃ ch ∈ chains m, ∃ x ∈ forms ch, hl.f R cm B x.2
    · rw [if_pos c2]; nofun
    rw [if_neg c2, if_neg fun e : _ ∧ _ => c3 e.2,
      if_pos ⟨c1.1, c1.2.1, fair_of P (hl := splice) (fun _ _ _ _ => And.left) c1.2.2.choose_spec c3⟩]
    simp only [gameR]
    generalize moveR P S E h B (m.move s) = r
    rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only []
    · exact ih _ _ _ _ _ _
    · exact ih _ _ _ _ _ _
    · split_ifs
      all_goals first | exact ih _ _ _ _ _ _ | exact Option.some.inj | nofun
end NodeHiding
