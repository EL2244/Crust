import Vrf.Symmetric.ManyIdeal.Proof.Games
import Vrf.Symmetric.Ideal.Proof.Short
import Vrf.Qrom.Played
/-! # Many owners of Ascon keys -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Core Vrf.Ascon Qrom Function Fintype
set_option exponentiation.threshold 600
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} (In : Type) {e : (z : Z') → Prog Z V (V' z)}

theorem mode_apart : (mode X In e).Apart := ⟨fun _ _ h => by cases h; rfl, fun _ _ h => Sum.inr.inj h, fun _ _ _ => nofun⟩
theorem loadsAny : (mode X In e).LoadAny 3 2 3 2 loadAny := by
  have k : (Nat.card maskHom.ker : ℝ) ≤ 256 := by exact_mod_cast mask_ker
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [Keys.card_selfKey, loadAny]; norm_num
  · rw [Keys.card_selfKey, loadAny]; exact (div_le_div_of_nonneg_right (b := 262) (by push_cast; linarith) (by positivity)).trans (by norm_num)
theorem badAny (he : ∀ z, NoDraw (e z)) (h₁ : ∀ d, NoDraw (X.x₁ d)) (h₂ : ∀ d, NoDraw (X.x₂ d)) {E : Env Z V} (hE : Whole E) (n m : ℕ) (W : ℝ) :
    (mode X In e).rare 3 n W + (mode X In e).piles m 2 3 + m * (mode X In e).fat (law X In) E 2 ≤ rareAny n m W + m * fat X In e E := by
  have b := mul_le_mul_of_nonneg_left (fat_le In he h₁ h₂ hE) (Nat.cast_nonneg (α := ℝ) m)
  have c : (mode X In e).piles m 2 3 = m.choose 3 / 2 ^ 256 + m.choose 4 / 2 ^ 416 := by
    simp only [Ideal.Mode.piles, Keys.card_selfKey, card_block, show card (Math.Bits 128) = 2 ^ 128 by simp]; push_cast; ring
  have r : (Nat.card maskHom.range : ℝ) ≤ 2 ^ 128 := by exact_mod_cast mask_range
  have d : (mode X In e).rare 3 n W ≤ rare n W := by
    simp only [Ideal.Mode.rare, rare, Keys.card_selfKey, card_block]
    refine add_le_add (add_le_add ?_ (le_of_eq ?_)) (le_of_eq (by norm_num))
    · rw [div_eq_mul_one_div (n.choose 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right r (by positivity)).trans (by norm_num)) (by positivity)
    · push_cast; ring
  rw [rareAny]; linarith
theorem regenAny {Q K : Type} {A : Q → Type} (C : Keyed Q A K) {k v o} (h : k = C.keygen) (h' : v = C.value) (h'' : o = C.offset) (m E) :
    (∀ B, (⟨C.PK, C.Key, C.In, C.Val, k, v, o⟩ : Keyed Q A K).listingAny m E B = C.listingAny m E B) ∧ ∀ ν η B,
      (⟨C.PK, C.Key, C.In, C.Val, k, v, o⟩ : Keyed Q A K).tellingAny m E ν η B = C.tellingAny m E ν η B := by
  subst h h' h''; exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
theorem listingAny (H : Ideal.ListingAny) : ListingAny := by
  intro Z Z' V V' X In e E he h₁ h₂ hE m B q d h q' d' u n g g' ⟨b1, b2, b3⟩ hg hl
  let S := ((keyedOn X In e).crowd m).values.guessing; let S' := ((mode X In e).keyed.crowd m).values.guessing
  have k (c) : S.mark c = S'.mark c ∧ onP (S := S) c = Ideal.Mode.onP (S := S') c ∧ onH (S := S) c = Ideal.Mode.onH (S := S') c ∧
      requests (S := S) c = Ideal.Mode.requests (S := S') c ∧ guesses (S := S) c = Ideal.Mode.guesses (S := S') c := by
    rcases c with ((((_ | _ | _) | _) | _) | _) | _ | _ | _ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [funext fun c => (k c).1] at b1 b2
  rw [funext fun c => (k c).2.1] at b1; rw [funext fun c => (k c).2.2.1] at b2; rw [funext fun c => (k c).2.2.2.1] at b3
  rw [funext fun c => (k c).2.2.2.2] at hg
  have := H _ _ _ _ _ (mode X In e) _ E m _ _ _ _ _ _ (mode_ok In he h₁ h₂) (mode_apart In) hE (loadsAny In) (loads In).2
    B q d h q' d' u n g g' ⟨b1, b2, b3⟩ hg hl
  rw [show ((card (mode X In e).X : ℕ) : ℝ) = 2 ^ 320 by rw [card_block]; norm_num] at this
  refine ((regenAny (mode X In e).keyed (keygen_eq In) (value_eq In) rfl m _).1 B).trans_le (this.trans ?_)
  linarith [badAny In he h₁ h₂ hE n m (work q' d' (u + m + 1 : ℕ)), show (g' : ℝ) * (1 / 2 ^ 128) = g' / 2 ^ 128 by ring]
theorem tellingAny (H : Ideal.TellingAny) : TellingAny := by
  intro Z Z' V V' X In e E he h₁ h₂ hE m B q d h q' d' u n ⟨b1, b2, b3⟩
  let S := (keyedOn X In e).testedAny m; let S' := (mode X In e).keyed.testedAny m
  have k (c) : S.mark c = S'.mark c ∧ onP (S := S) c = Ideal.Mode.onP (S := S') c ∧ onH (S := S) c = Ideal.Mode.onH (S := S') c ∧
      requests (S := S) c = Ideal.Mode.requests (S := S') c := by
    rcases c with ((((_ | _ | _) | _) | _) | _) | _ | _ | _ <;> exact ⟨rfl, rfl, rfl, rfl⟩
  rw [funext fun c => (k c).1] at b1 b2
  rw [funext fun c => (k c).2.1] at b1; rw [funext fun c => (k c).2.2.1] at b2; rw [funext fun c => (k c).2.2.2] at b3
  have := H _ _ _ _ _ (mode X In e) _ E m _ _ _ _ _ _ (mode_ok In he h₁ h₂) (mode_apart In) hE (loadsAny In) (loads In).2
    B q d h q' d' u n ⟨b1, b2, b3⟩
  have x : max (2 * loadAny) (1 / 2 ^ 128) = max (2 * loadAny) 0 := by rw [max_eq_left, max_eq_left] <;> norm_num [loadAny]
  have s (c : ℝ) (hc : c ≤ 2 * loadAny) (W : ℝ) (hW : 0 ≤ W) : √(W * (c - 2 * loadAny)) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hW (by linarith))
  refine ((regenAny (mode X In e).keyed (keygen_eq In) (value_eq In) rfl m _).2 _ _ B).trans_le (this.trans ?_)
  simp only [Ideal.splitAny, Ideal.roundsAny, x, s _ (by norm_num [loadAny] : (1 : ℝ) / 2 ^ 128 ≤ _) (work ..) (sq_nonneg _),
    s 0 (by norm_num [loadAny]) (work ..) (sq_nonneg _)]
  linarith [badAny In he h₁ h₂ hE n m (work q' d' (u + m + 1 : ℕ))]

/-! ## Figures -/
theorem choose_few {m : ℕ} (hm : m ≤ 2 ^ 64) : (m.choose 3 : ℝ) / 2 ^ 256 + m.choose 4 / 2 ^ 416 ≤ m / 2 ^ 130 := by
  have h : (m : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hm
  have a : (m.choose 3 : ℝ) ≤ m ^ 3 / 6 := by simpa [Nat.factorial] using Nat.choose_le_pow_div (α := ℝ) 3 m
  have b : (m.choose 4 : ℝ) ≤ m ^ 4 := by exact_mod_cast Nat.choose_le_pow m 4
  have c : (m : ℝ) ^ 3 ≤ (2 ^ 64) ^ 2 * m := by rw [pow_succ]; gcongr
  have d : (m : ℝ) ^ 4 ≤ (2 ^ 64) ^ 3 * m := by rw [pow_succ]; gcongr
  have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  linarith
theorem tellingAny128 (H : TellingAny) : TellingAny128 := by
  intro Z Z' V V' X In e E he h₁ h₂ hE m B q d h q' d' u n W b hn w w' hW hf
  have := (H Z Z' V V' X In e E he h₁ h₂ hE m B q d h q' d' u n b).trans (add_le_add_left (add_le_add_left (min_le_right _ _) _) _)
  have c := choose_le (n := n) (by omega)
  have c' := choose_few (m := m) (by omega)
  have hn' : (n : ℝ) + m ≤ 2 ^ 64 := by exact_mod_cast hn
  have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); have m0 := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have f := mul_le_mul_of_nonneg_left hf m0
  have x0 : 0 ≤ work q (max d (n + 1)) h := sq_nonneg _
  have y0 : 0 ≤ work q' d' (u + m + 1 : ℕ) := sq_nonneg _
  simp only [Ideal.roundsAny, rareAny, rare] at this
  generalize work q (max d (n + 1)) h = x at *
  generalize work q' d' (u + m + 1 : ℕ) = y at *
  have s1 : √(8 * x * loadAny) ≤ √(8.19 * W / 2 ^ 128) := Real.sqrt_le_sqrt (by rw [loadAny]; linarith)
  have s2 : √(x * (0 - 2 * loadAny)) = 0 := Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos x0 (by norm_num [loadAny]))
  have a4 : y ^ 4 / 2 ^ 552 ≤ (W / 2 ^ 138) ^ 4 := by rw [div_pow, ← pow_mul]; gcongr
  have a2 : y ^ 2 ≤ (2 ^ 128) ^ 2 := by gcongr; linarith
  rw [s2, loadAny] at this
  rw [loadAny] at s1
  linarith
theorem shortAny : ShortAny := fun In Z V m => by
  intro M
  have N : card M.Key = 2 ^ 128 := by simp [M, Ascon.Key, Lane]
  have l := (short_holds In Empty (fun _ => Unit) .closed).2.1.2.2
  refine ⟨⟨fun _ _ h => Sum.inl.inj h, fun _ _ h => Sum.inr.inj h, fun _ _ _ => nofun⟩, ⟨by norm_num, by rw [N]; norm_num, ?_⟩, ?_⟩
  · rw [N] at l ⊢
    change ((Nat.card M.out.ker : ℝ) + (1 : ℕ)) / _ ≤ _ at l
    push_cast at l ⊢; linarith
  · rw [Ideal.Mode.piles, N, show card M.X = 2 ^ 320 from card_block, show card M.S = 2 ^ 128 by simp [M]]; push_cast; ring

/-! ## At Ascon's permutation -/
theorem atAsconAny : AtAsconAny := by
  intro Z Z' V V' X In e he h₁ h₂ E m C E'
  have law {α : Type} (p : Prog _ (OnP (V := V) X In) α) : E'.law p = _ := law_ascon E p
  have key : _ = C.keygen := keygen_ascon X e he h₁ h₂
  have val (pk k x) : ((keyedOn X In e).value pk k x).via (Ideal.drop (both Ascon.P)) = C.value pk k x := rfl
  refine ⟨fun B => ?_, fun ν η B => ?_⟩
  · simp only [Keyed.listingAny, System.chance, Env.Pr, law, System.game, Quantum.Code.run, via_bind, via_map, via_each, key, via_serve, computed,
      serve_via, bind_map_left]
    refine congrArg (fun p => (E.law p True).toReal) (congrArg _ (funext fun y => congrArg₂ _ (congrArg (Prog.serve · _ _) ?_) ?_))
    · funext x s
      rcases x with (_ | _) | _ | (a | _) | a <;> first | rfl | exact a.elim
    · funext r
      simp only [Keyed.listsAny, via_pure, early_iff]; rfl
  · have r : ((keyedOn X In e).testedAny m).real E' B = (C.testedAny m).real E fun pk => computed X In (B pk) := by
      simp only [System.real, Env.Pr, law, System.bare, Quantum.Code.run, via_bind, via_map, via_each, key, via_serve, computed, serve_via,
        bind_map_left]
      refine congrArg (fun p => (E.law p True).toReal) (congrArg _ (funext fun y => congrArg₂ _ (congrArg (Prog.serve · _ _) ?_) rfl))
      funext x s
      rcases x with (_ | _) | _ | a | a
      iterate 2 rfl
      · simp only [via_map, val]; rfl
      · exact a.elim
      · rfl
    have i : E'.Pr ((((keyedOn X In e).blankAny m ν).game fun _ => η).run B ()) =
        E.Pr (((C.blankAny m ν).game fun _ => η).run (fun pk => computed X In (B pk)) ()) := by
      rw [Env.Pr, law]
      refine congrArg (fun p => (E.law p True).toReal) ?_
      simp only [via_bind, via_serve, serve_via, Layer.run, aside_via, computed]
      refine congr (congrArg aside (funext fun z => by cases z <;> rfl)) (congrArg (Prog.draw _) (funext fun pk => ?_))
      show Prog.bind (Prog.serve _ (B pk) ((), [])) _ = Prog.bind (Prog.serve _ (B pk) ((), [])) _
      refine congrArg₂ Prog.bind (congrArg (Prog.serve · (B pk) ((), [])) ?_) rfl
      funext x s
      rcases x with (_ | _) | _ | a | a <;> first | rfl | exact a.elim
    exact congrArg₂ (fun a b => |a - b|) r i
end Vrf.Symmetric.AsconVrf
