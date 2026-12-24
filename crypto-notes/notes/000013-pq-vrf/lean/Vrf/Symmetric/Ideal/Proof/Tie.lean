import Vrf.Symmetric.Ideal.Proof.Top
/-! # The figures, and the games at Ascon's own permutation -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Core Vrf.Ascon Qrom Fintype
open Keys (Key lift place half)
set_option exponentiation.threshold 600

theorem choose_le {n : ℕ} (hn : n ≤ 2 ^ 64) : (n.choose 2 : ℝ) / 2 ^ 192 ≤ n / 2 ^ 129 := by
  have : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  rw [Nat.cast_choose_two, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
theorem telling128 (H : Telling) : Telling128 := by
  intro Z Z' V V' X In e E he h₁ h₂ hE B q d h q' d' u n W b hn w w' hW hf
  have := (H Z Z' V V' X In e E he h₁ h₂ hE B q d h q' d' u n b).trans (add_le_add_left (add_le_add_left (min_le_right _ _) _) _)
  have c := choose_le hn
  have hn' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have x0 : 0 ≤ work q (max d (n + 1)) h := sq_nonneg _
  have y0 : 0 ≤ work q' d' (u + 2 : ℕ) := sq_nonneg _
  simp only [Ideal.rounds, rare] at this
  generalize work q (max d (n + 1)) h = x at *
  generalize work q' d' (u + 2 : ℕ) = y at *
  have s1 : √(8 * x * load) ≤ √(8.07 * W / 2 ^ 128) := Real.sqrt_le_sqrt (by rw [load]; linarith)
  have s2 : √(x * (0 - 2 * load)) = 0 := Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos x0 (by norm_num [load]))
  have a4 : y ^ 4 / 2 ^ 552 ≤ (W / 2 ^ 138) ^ 4 := by rw [div_pow, ← pow_mul]; gcongr
  have a2 : y ^ 2 ≤ (2 ^ 128) ^ 2 := by gcongr; linarith
  rw [s2, load] at this
  rw [load] at s1
  linarith

theorem aside_via {Q Q' Z α : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
    (h : (x : Q) → Prog Q' R' (R x)) (p : Prog (Q ⊕ Z) (Two R V) α) : (aside ν p).via h = aside ν (p.via (Proof.onLeft h)) := by
  simp only [aside, via_map, via_serve, serve_via]
  congr 2; funext x t
  rcases x with x | x
  · simp only [Proof.onLeft, left, serve_via, serve_call, keeps, via_map, via_call, serve_still, via_self]
  · simp only [Proof.onLeft, serve_call, keeps]; split <;> rfl
theorem early_iff {Q K : Type} {A : Q → Type} (C : Keyed Q A K) (l) : C.Early l ↔ ∃ x y l',
    ⟨.act (.inr (x, y)), ()⟩ :: l' <:+ l ∧ (∀ r, ⟨.output x, r⟩ ∉ l') ∧ ⟨.output x, some y⟩ ∈ l := by
  simp only [Keyed.Early, System.Fresh, System.Opened, and_false, exists_false, not_false_eq_true, true_and]
theorem blank_via {Q Q' K PK Key In Val : Type} {A : Q → Type} {A' : Q' → Type} (t : (y : Q') → A' y) (k v o k' v' o')
    (h : (c : (Q ⊕ Q') ⊕ Asks In Empty K) → Prog (Q ⊕ Asks In Empty K) (Two A (Asks.Reply Val (fun _ => Unit) fun _ => Option Key))
      (Two (Two A A') (Asks.Reply Val (fun _ => Unit) fun _ => Option Key) c))
    (h₁ : ∀ c, h (.inl (.inl c)) = left (call c)) (h₂ : ∀ c, h (.inl (.inr c)) = pure (t c)) (h₃ : ∀ c, h (.inr c) = right (call c)) (ν η B) :
    ((((⟨PK, Key, In, Val, k, v, o⟩ : Keyed _ (Two A A') K).blank ν).game fun _ => η).run B ()).via (Ideal.drop t) =
      (((⟨PK, Key, In, Val, k', v', o'⟩ : Keyed _ A K).blank ν).game fun _ => η).run (fun pk => (B pk).via h) () := by
  simp only [via_bind, via_serve, serve_via, Layer.run, aside_via]
  refine congr (congrArg aside (funext fun z => by cases z <;> rfl)) (congrArg (Prog.draw ν) (funext fun pk => ?_))
  show Prog.bind (Prog.serve _ (B pk) ((), [])) _ = Prog.bind (Prog.serve _ (B pk) ((), [])) _
  refine congrArg₂ Prog.bind (congrArg (Prog.serve · (B pk) ((), [])) ?_) rfl
  funext x s
  rcases x with (_ | _) | _ | a | a
  · rw [h₁]; rfl
  · rw [h₂]; rfl
  · rw [h₃]; rfl
  · exact a.elim
  · rw [h₃]; rfl
theorem back_perm (s : Block) : back 11 1 (both Ascon.P (true, s)) = fwd 0 11 s := Ascon.back_perm s
theorem law_ascon {Q α : Type} {R : Q → Type} (E : Env Q R) (p : Prog _ (Two R fun _ : Bool × Block => Block) α) :
    (beside E (.fixed (both Ascon.P))).law p = E.law (p.via (Ideal.drop (both Ascon.P))) :=
  (Ideal.law_table E (.pure ()) (fun _ => both Ascon.P) p).trans ((E.law_sample_seq ..).trans (PMF.pure_bind ..))
theorem keygen_ascon {Z Z' In : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (e : (z : Z') → Prog Z V (V' z)) (he h₁ h₂) :
    (keyedOn X In e).keygen.via (Ideal.drop (both Ascon.P)) = (frame X In e he h₁ h₂).keyed.keygen := by
  have l {α : Type} (p : Prog _ (Two (Ans X In) V) α) : (left p).via (Ideal.drop (R' := fun _ : Bool × Block => Block) (both Ascon.P)) = p := by
    rw [left, via_via]; exact via_self p
  simp only [via_bind, via_sample, via_pure, l, via_call, Ideal.drop, pure_bind, Keys.Expand.commit, run,
    _root_.map_bind, map_pure, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun s => congrArg _ (funext fun k => congrArg _ (funext fun c => ?_)))
  rw [back_perm]
theorem atAscon : AtAscon := by
  intro Z Z' V V' X In e he h₁ h₂ E C E'
  have law {α : Type} (p : Prog _ (OnP (V := V) X In) α) : E'.law p = _ := law_ascon E p
  have key : _ = C.keygen := keygen_ascon X e he h₁ h₂
  have val (pk k x) : ((keyedOn X In e).value pk k x).via (Ideal.drop (both Ascon.P)) = C.value pk k x := rfl
  refine ⟨fun B => ?_, fun ν η B => ?_⟩
  · simp only [Keyed.listing, System.chance, Env.Pr, law, System.game, Quantum.Code.run, via_bind, via_map, key, via_serve, computed,
      serve_via]
    refine congrArg (fun p => (E.law p True).toReal) (congrArg _ (funext fun y => congrArg₂ _ (congrArg (Prog.serve · _ _) ?_) ?_))
    · funext x s
      rcases x with (_ | _) | _ | (a | _) | a <;> first | rfl | exact a.elim
    · funext r
      simp only [Keyed.lists, via_pure, early_iff]; rfl
  · have r : (keyedOn X In e).tested.real E' B = C.tested.real E fun pk => computed X In (B pk) := by
      simp only [System.real, Env.Pr, law, System.bare, Quantum.Code.run, via_bind, via_map, key, via_serve, computed, serve_via]
      refine congrArg (fun p => (E.law p True).toReal) (congrArg _ (funext fun y => congrArg₂ _ (congrArg (Prog.serve · _ _) ?_) rfl))
      funext x s
      rcases x with (_ | _) | _ | a | a
      iterate 2 rfl
      · simp only [via_map, val]; rfl
      · exact a.elim
      · rfl
    have i : E'.Pr ((((keyedOn X In e).blank ν).game fun _ => η).run B ()) =
        E.Pr (((C.blank ν).game fun _ => η).run (fun pk => computed X In (B pk)) ()) := by
      rw [Env.Pr, law]
      exact congrArg (fun p => (E.law p True).toReal) (blank_via (both Ascon.P) _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ν η B)
    exact congrArg₂ (fun a b => |a - b|) r i
end Vrf.Symmetric.AsconVrf
