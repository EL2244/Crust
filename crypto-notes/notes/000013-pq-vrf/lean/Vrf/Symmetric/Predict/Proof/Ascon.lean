import Vrf.Symmetric.Predict.Proof.Top
import Vrf.Symmetric.Ideal.Proof.Tie
/-! # Prediction for the Ascon mode -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Core Vrf.Ascon Qrom Fintype Symmetric.Ideal
open Keys (Key)

theorem reprobe {Q K A Pk : Type} {R : Q → Type} [Fintype A] [Nonempty A] {Seen : Pk → Type} (C : Keyed Q R K) {k} (h : k = C.keygen) (see E g B) :
    (probedBy (⟨C.PK, C.Key, C.In, C.Val, k, C.value, C.offset⟩ : Keyed Q R K) (A := A) (Seen := Seen) see).chance E (System.predicts _ g) B =
      (probedBy C see).chance E (System.predicts _ g) B := by subst h; rfl
theorem thick_nonneg {Z G K : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K) (m j n) : 0 ≤ M.thick m j n := by
  unfold Mode.thick; positivity
theorem marksP {Z Z' A Pk : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (In : Type) (e : (z : Z') → Prog Z V (V' z))
    [Fintype A] [Nonempty A] {Seen : Pk → Type} (see : Option (Key × A) → (p : Pk) → Seen p) (c : Calls In Z ⊕ Asks In Empty (Pk ⊕ In × Block)) :
    let S := probedBy (keyedOn X In e) see; let S' := (mode X In e).probed see
    S.mark c = S'.mark c ∧ onP (S := S) c = Mode.onP (S := S') c ∧ onChecks c = (mode X In e).onChecks see c ∧
      requests (S := S) c = Mode.requests (S := S') c := by
  rcases c with ((((_ | _ | _) | _) | _) | _) | _ | a | _ | _
  all_goals first | exact a.elim | refine ⟨rfl, rfl, ?_, rfl⟩; simp only [onChecks, Mode.onChecks]
set_option exponentiation.threshold 2000
theorem thick_le {n : ℕ} (hn : n ≤ 2 ^ 64) : (2 * ((2 ^ 320 : ℕ) : ℝ) ^ 2 * ((2 ^ 136 : ℕ) : ℝ) ^ (4 + 1) / ((2 ^ 320 : ℕ).descFactorial (4 + 1) : ℕ) +
    ((2 ^ 320 : ℕ) : ℝ) * ((n + 1).choose (3 + 1) : ℕ) * (((2 ^ 136 : ℕ) : ℝ) / ((2 ^ 320 : ℕ) : ℝ)) ^ (3 + 1)) ≤ 1 / 2 ^ 150 := by
  have hn' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have c : ((n + 1).choose (3 + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (3 + 1) := by exact_mod_cast Nat.choose_le_pow _ _
  replace c := c.trans (pow_le_pow_left₀ (by positivity) (show ((n + 1 : ℕ) : ℝ) ≤ 2 ^ 65 by push_cast; linarith) _)
  generalize ((n + 1).choose (3 + 1) : ℝ) = C at c
  norm_num [Nat.descFactorial] at c ⊢
  linarith
theorem figure {τ r f W q : ℝ} {d h q' d' u n g : ℕ} (q0 : 0 ≤ q) (t0 : 0 ≤ τ) (th : τ ≤ 1 / 2 ^ 150)
    (z : r ≤ rare (n + 1) (work q' d' (2 * u + g + 3 : ℕ)) + f) (hn : n ≤ 2 ^ 64) (w : work q (max d (n + 2)) (h + g) ≤ W)
    (w' : work q' d' (2 * u + g + 3 : ℕ) ≤ W) (hW : W ≤ 2 ^ 128) (hf : f ≤ 1 / 2 ^ 234) : let μ := max (2 * load) (1 / 2 ^ 128) + τ
    (√(r + μ * (h + g) + 2 * (n + 2) * load) + 2 * √(μ * q * d) + √(8 * load * q * (n + 2))) ^ 2 ≤
      (√(8.08 * W / 2 ^ 128) + √((W / 2 ^ 138) ^ 4 + 1 / 2 ^ 62)) ^ 2 := by
  intro μ
  have hn' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have em : μ = 2 * load + τ := congrArg (· + τ) (max_eq_left (by norm_num [load]))
  clear_value μ
  have l0 : 0 < load := by norm_num [load]
  have c : ((n + 1).choose 2 : ℝ) ≤ (2 ^ 64 + 1) * 2 ^ 64 / 2 := by
    rw [Nat.cast_choose_two]; push_cast; rw [add_sub_cancel_right]; gcongr
  have y0 : 0 ≤ work q' d' (2 * u + g + 3 : ℕ) := sq_nonneg _
  have R : r + 2 * (n + 2) * load ≤ (W / 2 ^ 138) ^ 4 + 1 / 2 ^ 62 := by
    rw [rare] at z; rw [load]
    generalize work q' d' (2 * u + g + 3 : ℕ) = y at *
    have a4 : y ^ 4 / 2 ^ 552 ≤ (W / 2 ^ 138) ^ 4 := by rw [div_pow, ← pow_mul]; gcongr
    have a2 : y ^ 2 ≤ (2 ^ 128) ^ 2 := by gcongr; linarith
    linarith
  have W0 : 0 ≤ W := y0.trans w'
  have s : √((h : ℝ) + g) + 2 * √(q * max (d : ℝ) (n + 2)) ≤ √W := Real.le_sqrt_of_sq_le w
  have m0 : 0 ≤ μ := by rw [em]; positivity
  have s1 : √(r + μ * (h + g) + 2 * (n + 2) * load) ≤ √((W / 2 ^ 138) ^ 4 + 1 / 2 ^ 62) + √μ * √(h + g) := by
    rw [← Real.sqrt_mul m0]
    have a : 0 ≤ (W / 2 ^ 138) ^ 4 + 1 / 2 ^ 62 := by positivity
    have b : 0 ≤ μ * (h + g) := by positivity
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt a, Real.sq_sqrt b]
    linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg ((W / 2 ^ 138) ^ 4 + 1 / 2 ^ 62))) (Real.sqrt_nonneg (μ * (h + g)))]
  have s2 : √(μ * q * d) ≤ √μ * √(q * max (d : ℝ) (n + 2)) := by
    rw [← Real.sqrt_mul m0, mul_assoc]; gcongr; exact le_max_left ..
  have s3 : √(8 * load * q * (n + 2)) ≤ 2 * (√μ * √(q * max (d : ℝ) (n + 2))) := by
    rw [← Real.sqrt_mul m0, Keyed.Root.two_root, mul_assoc (8 * load)]
    exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by gcongr; exact le_max_right ..) (by positivity) (by positivity))
  have s4 : 2 * (√μ * √W) ≤ √(8.08 * W / 2 ^ 128) := by
    rw [← Real.sqrt_mul m0, Keyed.Root.two_root]
    have : 4 * μ ≤ 8.08 / 2 ^ 128 := by rw [em, load]; linarith
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right this W0).trans_eq (by ring))
  have s5 := mul_le_mul_of_nonneg_left s (Real.sqrt_nonneg μ)
  have s6 := mul_nonneg (Real.sqrt_nonneg μ) (Real.sqrt_nonneg ((h : ℝ) + g))
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
theorem predicting128 : Predicting128 := by
  intro Z Z' V V' X In e E he h₁ h₂ hE A Pk _ _ Seen _ see B r q d h q' d' u n g W S t b1 b2 b3 hn w w' hW hf
  have k := marksP X In e see
  rw [funext fun c => (k c).1] at b1 b2
  rw [funext fun c => (k c).2.1] at b1; rw [funext fun c => (k c).2.2.1] at b2; rw [funext fun c => (k c).2.2.2] at b3
  obtain ⟨x, y, z⟩ := bridge In he h₁ h₂ hE (n := n + 1) (W := work q' d' (2 * u + g + 3 : ℕ))
  have := Predict.predicting _ _ _ _ _ (mode X In e) _ E _ _ _ _ (mode_ok In he h₁ h₂) hE x y A Pk Seen see B r q d h q' d' u n g 4 3 _ t
    (by rw [Keys.card_selfKey]; norm_num) (by rw [card_block]; norm_num) b1 b2 b3
  refine ((reprobe (mode X In e).keyed (keygen_eq In) see _ g B).le.trans this).trans (add_le_add ?_ (by rw [card_block]; norm_num))
  have th : (mode X In e).thick 4 3 (n + 1) ≤ 1 / 2 ^ 150 := by
    have a : card (mode X In e).X = 2 ^ 320 := card_block
    have b : card (mode X In e).Key = 2 ^ 136 := Keys.card_selfKey
    rw [Mode.thick, a, b]; exact thick_le hn
  exact figure (by positivity) (thick_nonneg ..) th z hn w w' hW hf
theorem paddedShare : PaddedShare := by
  rintro In Gp _ _ (g | g)
  · refine le_trans (le_of_eq ?_) (offset_share g.2)
    simp only [mass, ← mean_ind, mean_unif_prod]
    simp [padded]
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_ind _ _).ge.trans ?_)
    rw [show ENNReal.ofReal (1 / 2 ^ 128) = 1 / 2 ^ 128 by rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp]
    refine le_trans (mean_mono _ fun s _ => ind_mono (p' := s.2 g.1 g.2.1 + g.2.2.1 s.1 = g.2.2.2) fun h => by simpa [padded] using h) ?_
    exact Vole.Cipher.mean_shift (fun s : Key × (In → Gp → Math.Bits 128) => s.2 g.1 g.2.1 + g.2.2.1 s.1)
      (fun t => Equiv.prodCongr (.refl _) (Equiv.addRight (Pi.single g.1 (Pi.single g.2.1 t)))) (fun t s => by simp [add_right_comm]) _
theorem predictsAtAscon : PredictsAtAscon := by
  intro Z Z' V V' X In e he h₁ h₂ E A Pk _ _ Seen see g B S S'
  have law {α : Type} (p : Prog _ (OnP (V := V) X In) α) : (beside E (.fixed (both Ascon.P))).law p = E.law (p.via (Ideal.drop (both Ascon.P))) :=
    (Ideal.law_table E (.pure ()) (fun _ => both Ascon.P) p).trans ((E.law_sample_seq ..).trans (PMF.pure_bind ..))
  have l {α : Type} (p : Prog _ (Two (Ans X In) V) α) : (left p).via (Ideal.drop (R' := fun _ : Bool × Block => Block) (both Ascon.P)) = p := by
    rw [left, via_via]; exact via_self p
  have key : (keyedOn X In e).keygen.via (Ideal.drop (both Ascon.P)) = (frame X In e he h₁ h₂).keyed.keygen := by
    simp only [via_bind, via_sample, via_pure, l, via_call, Ideal.drop, pure_bind, Keys.Expand.commit, run,
      _root_.map_bind, map_pure, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun s => congrArg _ (funext fun k => congrArg _ (funext fun c => ?_)))
    rw [back_perm]
  have start : S.start.via (Ideal.drop (both Ascon.P)) = S'.start := by simp only [S, S', via_bind, via_sample, via_pure, key]
  simp only [System.chance, Env.Pr, law, System.game, Quantum.Code.run, via_bind, via_map, start, via_serve, computed, serve_via]
  refine congrArg (fun p => (E.law p True).toReal) (congrArg _ (funext fun y => congrArg₂ _ (congrArg (Prog.serve · _ _) ?_) ?_))
  · funext x s
    rcases x with (_ | _) | _ | a | _ | _ <;> first | rfl | exact a.elim
  · funext r
    have F (x) : System.Fresh (S := S) r.2.2.2 x = System.Fresh (S := S') r.2.2.2 x := by simp [System.Fresh, System.Opened, S, S']
    simp only [System.predicts, F]
    induction r.1.take g with
    | nil => rfl
    | cons a w ih => simp only [anyOf, List.foldr, via_bind, via_map, via_pure] at ih ⊢; rw [ih]; rfl
end Vrf.Symmetric.AsconVrf
