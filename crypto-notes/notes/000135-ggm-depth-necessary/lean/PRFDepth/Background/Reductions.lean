import PRFDepth.Background.Rounds
import Shared.Probability.Basic
/-! # Elementary facts about reductions -/
namespace PRFDepth
open Cryptography Shared

variable {m : ℕ → ℕ} {G G' H : Game m}

theorem finite_sigma_le (U : ℕ → Type) [∀ n, Finite (U n)] (L : ℕ) : {p : Σ n, U n | p.1 ≤ L}.Finite :=
  (Set.finite_range fun p : Σ n : Fin (L + 1), U n => (⟨p.1, p.2⟩ : Σ n, U n)).subset
    fun p h => ⟨⟨⟨p.1, Nat.lt_succ_of_le h⟩, p.2⟩, rfl⟩

theorem Game.finite_calls (G : Game m) [∀ n, Finite (G.Input n)] (L : ℕ) : {q : G.Call | q.length ≤ L}.Finite := by
  refine (((finite_sigma_le Str L).image .oracle).union
    ((finite_sigma_le G.Input L).image fun p => Game.Call.adversary p.1 p.2)).subset ?_
  rintro (p | ⟨n, x⟩) h
  exacts [.inl ⟨p, h, rfl⟩, .inr ⟨⟨n, x⟩, h, rfl⟩]

/-- The advantage at one length depends on finitely many answers. -/
theorem Reduction.advantage_congr {R : Reduction G (pseudorandomness m)} {k S L : ℕ} (hR : R.Within k S (·.length ≤ L))
    (hk : k ≤ L) {f f' : Oracle m} {A A' : G.Adversary}
    (agree : ∀ q : G.Call, q.length ≤ L → G.answers f' A' q = G.answers f A q) : R.advantage f' A' k = R.advantage f A k :=
  Law.ex_congr _ fun c => congrArg₂ (gap · (unif _) ·) (law_congr fun z => agree (.oracle ⟨k, z⟩) hk)
    (funext fun y => (hR c y).inRounds.dependsOn agree)

/-- To give a polynomial reduction, it is enough to say what it computes. -/
theorem exists_reduction {Coins : ℕ → Type} (coins : ∀ k, Law (Coins k))
    (D : ∀ k, Coins k → H.Input k → (∀ q, G.Answer q) → H.Output k) {S : ℕ → ℕ} (hS : PolyBounded S)
    (calls : ∀ k c y, InRounds (S k) 1 (fun q : G.Call => q.length ≤ S k) (D k c y)) :
    ∃ R : Reduction G H, R.IsPolynomial ∧
      ∀ f A k, R.advantage f A k = (coins k).ex fun c => H.advantage f k fun y => D k c y (G.answers f A) := by
  choose tree within computes using calls
  exact ⟨⟨Coins, coins, tree⟩, ⟨S, hS, within⟩, fun f A k => by simp only [Reduction.advantage, computes]⟩

/-- An adversary for `G` may put the question `ask` to an adversary for `G'` and return `reply`. A reduction could do that
itself. -/
theorem Reduction.IsPolynomial.imitate {R : Reduction G H} (hR : R.IsPolynomial) (ask : ∀ n, G.Input n → G'.Input n)
    (reply : ∀ n, G.Input n → G'.Output n → G.Output n) : ∃ R' : Reduction G' H, R'.IsPolynomial ∧
      ∀ f A, R'.advantage f A = R.advantage f fun n x => reply n x (A n (ask n x)) := by
  obtain ⟨S, hS, within⟩ := hR
  have calls (k c y) := (within k c y).inRounds.simulate (allowed' := fun q : G'.Call => q.length ≤ S k)
    (fun O : ∀ q, G'.Answer q => G.answers (fun p => O (.oracle p)) fun n x => reply n x (O (.adversary n (ask n x)))) <| by
      rintro (p | ⟨n, x⟩) short
      exacts [⟨.oracle p, id, short, fun _ => rfl⟩, ⟨.adversary n (ask n x), reply n x, short, fun _ => rfl⟩]
  obtain ⟨R', polynomial, same⟩ := exists_reduction R.coins _ hS calls
  exact ⟨R', polynomial, fun f A => funext (same f A)⟩

/-- What defeats every list of reductions defeats a single one. -/
theorem Game.Defeats.not_reducesTo {c : ℕ} (h : G.Defeats c H) : ¬G.ReducesTo c H := by
  rintro ⟨R, polynomial, works⟩
  obtain ⟨f, A, breaks, useless⟩ := h (fun _ => R) fun _ => polynomial
  exact useless 0 (works f A breaks)

/-! ## An adversary that asks fixed points -/

/-- An adversary that asks a fixed list of points gives its verdict on their values. -/
theorem interact_of_fixed {X Y : Type} {p : ℕ} (xs : Fin p → X) {A : List Y → X × Bool}
    (asks : ∀ ys (h : ys.length < p), (A ys).1 = xs ⟨ys.length, h⟩) (O : X → Y) :
    interact A O p [] = (A (List.ofFn fun i => O (xs i))).2 := by
  suffices ∀ left done, done + left = p →
      interact A O left ((List.ofFn fun i => O (xs i)).take done) = (A (List.ofFn fun i => O (xs i))).2 from
    this p 0 (zero_add p)
  intro left
  induction left with
  | zero => exact fun done total => by rw [List.take_of_length_le (by simp; omega), interact]
  | succ left ih =>
    intro done total
    have more : done < p := by omega
    rw [interact, ← ih (done + 1) (by omega), List.take_succ_eq_append_getElem (by simpa using more),
      asks _ (by simp; omega)]
    simp [more.le]

variable {X Y : Type} [Nonempty X] [Nonempty Y] {p : ℕ}

/-- The first of the points that has not been answered yet. -/
noncomputable def nextPoint (xs : Fin p → X) (ys : List Y) : X :=
  if h : ys.length < p then xs ⟨ys.length, h⟩ else Classical.arbitrary X

/-- The first `p` answers. -/
noncomputable def firstAnswers (p : ℕ) (ys : List Y) (i : Fin p) : Y := ys[i.val]?.getD (Classical.arbitrary Y)

theorem firstAnswers_ofFn (ys : Fin p → Y) : firstAnswers p (List.ofFn ys) = ys := funext fun i => by simp [firstAnswers]

theorem interact_fixed (xs : Fin p → X) (D : (Fin p → Y) → Bool) (O : X → Y) :
    interact (fun ys => (nextPoint xs ys, D (firstAnswers p ys))) O p [] = D fun i => O (xs i) := by
  rw [interact_of_fixed xs fun _ h => dite_eq_left h, firstAnswers_ofFn]

end PRFDepth
