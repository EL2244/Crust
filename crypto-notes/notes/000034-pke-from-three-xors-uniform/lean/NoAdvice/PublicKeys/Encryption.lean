import NoAdvice.PublicKeys.Encryption.IdealGame
import NoAdvice.PublicKeys.Encapsulation

/-! # Encryption that resists chosen ciphertexts

Given the punctured secret key and the session key, an algorithm can play the whole chosen-ciphertext game with the
attacker. So the game is a test of the session key, and we may replace that key by a uniform one. -/

noncomputable section
set_option synthInstance.maxSize 8192
namespace NoAdvice.Encryption
open Pke Unif
open scoped ContextFirst Fast

section One
variable {w B t J T : ℕ} (E : StringKem w B t J) (A : Attacker (V T × V (w + B)) (V (B + (t + J))) (V t) (V T))

def halves (x : V (w + B)) : V w × V B := (Pke.left x, Pke.right x)

/-- The encryption scheme: encapsulate a session key, and wrap the message with it. -/
def scheme : Scheme t (w + B) (w + B) B (B + (t + J)) where
  key ρ := Fin.append (E.key (halves ρ)).1 (E.key (halves ρ)).2
  encrypt x := wrap (E.encap (halves x.1.1, x.2)).1 (E.encap (halves x.1.1, x.2)).2 x.1.2
  decrypt x := unwrap (E.decap (halves x.1, Pke.left x.2)) x.2

theorem encrypt_key (m : V t) (ρ : V (w + B)) (r : V B) :
    (scheme E).encrypt (((scheme E).key ρ, m), r) = wrap (E.shown (halves ρ, r)).2.1 (E.session (halves ρ, r)) m := by
  simp only [scheme, halves, left_append, right_append]
  rfl

theorem law_halves : law (halves (w := w) (B := B)) = unif _ := law_bijective (Fin.appendEquiv w B).symm.bijective

/-- The scheme errs only with keys for which the encapsulation fails. -/
theorem errors_le : (unif _).pr (scheme E).Errs ≤ (unif _).pr E.Fails := by
  refine (Law.pr_mono _ fun ρ ⟨m, r, wrong⟩ => ⟨r, fun right => wrong ?_⟩).trans_eq (pr_of_unif law_halves _)
  rw [encrypt_key]
  simp only [scheme, unwrap, wrap, ciphertext, contents, left_append, right_append, Puncturable.shown, right, ite_true,
    LinearBits.add_add_cancel_right]

/-- The game as a reduction plays it, from the attacker's coins, what the encapsulation shows, and a session key. -/
def Played (b : F2) (x : V T × ((V w × V B) × V B × V w × F2 × V B) × SessionKey t J) : Prop :=
  A.Accepts (x.1, Fin.append x.2.1.1.1 x.2.1.1.2)
    (fun q => unwrap (if Pke.left q = x.2.1.2.1 then x.2.2 else E.decapOff (x.2.1.2.2, Pke.left q)) q)
    (wrap x.2.1.2.1 x.2.2) b

/-- Unless the key fails, this is the real game. -/
theorem game_close (b : F2) :
    |(scheme E).game A b - (law fun p : V T × _ => (p.1, E.shown p.2, E.session p.2)).pr (Played E A b)| ≤
      (unif _).pr E.Fails := by
  have real : (scheme E).game A b = (unif (V T × (V w × V B) × V B)).pr fun p =>
      A.Accepts (p.1, Fin.append (E.key p.2.1).1 (E.key p.2.1).2) (fun q => unwrap (E.decap (p.2.1, Pke.left q)) q)
        (wrap (E.shown p.2).2.1 (E.session p.2)) b := by
    refine Eq.trans ?_ (pr_of_unif (law_pair_unif law_id fun _ => law_pair_unif law_halves fun _ => law_id) _)
    simp only [Scheme.game, encrypt_key]
    rfl
  rw [real]
  refine ((Close.of_bad (unif (V T × (V w × V B) × V B)) (f := fun _ => .pure _) (g := fun _ => .pure _)
    (bad := fun p => E.Fails p.2.1) fun p ok => congrArg Law.pure ?_) fun x : Prop => x).trans_eq
    ((pr_unif_snd _).trans (pr_unif_fst _))
  refine congrArg (A.Accepts _ · _ b) (funext fun q => congrArg (unwrap · q) ?_)
  dsimp only
  split_ifs with same
  exacts [same ▸ not_not.1 (not_exists.1 ok p.2.2), (E.off _ _ _ same).symm]

/-- With a uniform session key, the two games are close. -/
theorem ideal_close {N : ℕ} (early : ∀ x, A.choose.rounds x ≤ N) (late : ∀ y, A.guess.rounds y ≤ N) :
    |(law fun p : V T × _ × _ => (p.1, E.shown p.2.1, p.2.2)).pr (Played E A 0) -
      (law fun p : V T × _ × _ => (p.1, E.shown p.2.1, p.2.2)).pr (Played E A 1)| ≤ 4 * N * (1 / 2 ^ J) := by
  rw [pr_law, pr_law, pr_unif_prod, pr_unif_prod]
  refine Law.abs_ex_sub_le_const _ fun coins => ?_
  rw [pr_unif_prod, pr_unif_prod (Ξ := (V w × V B) × V B)]
  refine Law.abs_ex_sub_le_const _ fun ω => ?_
  dsimp only
  generalize E.shown ω = x
  exact ideal_game A (early (coins, Fin.append x.1.1 x.1.2)) late (fun q => E.decapOff (x.2.2, q)) x.2.1
    fun x : Prop => x

end One

variable {α : Type} {e : α → Unif.Tree} {w B J t T : α → ℕ} {E : ∀ a, StringKem (w a) (B a) (t a) (J a)}
  (runs : Puncturable.Runs e E) (hw : PTime e w) (hB : PTime e B) (hJ : PTime e J) (ht : PTime e t)
include runs hw hB hJ ht

theorem scheme_runs : Scheme.Runs e fun a => scheme (E a) := by
  obtain ⟨_, _, _, -, -⟩ := runs
  refine ⟨hw.addNat hB, hB, ?_, ?_, ?_⟩ <;> unfold scheme wrap unwrap ciphertext contents halves Pke.left Pke.right <;>
    ptime

variable {A : ∀ a, Attacker (V (T a) × V (w a + B a)) (V (B a + (t a + J a))) (V (t a)) (V (T a))}
  (first : RunsWithOracle e fun a => (A a).choose) (second : RunsWithOracle e fun a => (A a).guess)
include first second

omit hw in
theorem pdec_played (b : F2) :
    PDec (ext e fun a => V (T a) × ((V (w a) × V (B a)) × V (B a) × V (w a) × F2 × V (B a)) × SessionKey (t a) (J a))
      fun p => Played (E p.1) (A p.1) b p.2 := by
  have := runs.decapOff
  unfold Played
  refine pdec_accepts (first.pull _ ptree_ext) (second.pull _ ptree_ext) (PSpace.cube ht.weaken).bounded _ _ _ b
    ?_ ?_ ?_
  · ptime
  · unfold unwrap contents Pke.left Pke.right
    ptime
  · unfold wrap ciphertext
    ptime

/-- **The advantage of every algorithm in the chosen-ciphertext game is negligible** (Theorem 8.2(a)). -/
theorem negligible_advantage [HasInput α] (h : Puncturable.Works e E) (hT : PTime e T)
    (tags : Negligible e fun a => 1 / 2 ^ J a) :
    Negligible e fun a => |(scheme (E a)).game (A a) 0 - (scheme (E a)).game (A a) 1| := by
  obtain ⟨N, hN, early⟩ := first.rounds.pbound.exists_forall_le (by ptime)
  obtain ⟨N', hN', late⟩ := second.rounds.pbound.exists_forall_le (by ptime)
  have tested (b) := (Secure.step h.secure fun a (coins : V (T a)) v => (coins, v)).test (fun a => Played (E a) (A a) b)
    (pdec_played runs hB hJ ht first second b)
  refine ((((tested 0).add (tested 1)).add (h.correct.add h.correct)).add
    (tags.mul ((PBound.const 4).mul (hN.add hN')))).mono fun a => ?_
  have chain {g₀ g₁ r₀ r₁ i₀ i₁ f δ : ℝ} (h₀ : |g₀ - r₀| ≤ f) (h₁ : |g₁ - r₁| ≤ f) (h : |i₀ - i₁| ≤ δ) :
      |g₀ - g₁| ≤ |r₀ - i₀| + |r₁ - i₁| + (f + f) + δ := by
    have := abs_le.1 (le_refl |r₀ - i₀|)
    have := abs_le.1 (le_refl |r₁ - i₁|)
    rw [abs_le] at h₀ h₁ h ⊢
    constructor <;> linarith
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact chain (game_close (E a) (A a) 0) (game_close (E a) (A a) 1) (ideal_close (E a) (A a)
    (fun x => (early ⟨a, x⟩).trans (Nat.le_add_right ..)) fun y => (late ⟨a, y⟩).trans (Nat.le_add_left ..))

end NoAdvice.Encryption
