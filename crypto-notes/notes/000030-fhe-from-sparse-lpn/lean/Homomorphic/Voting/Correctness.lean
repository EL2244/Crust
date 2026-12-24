import Homomorphic.Voting.Scheme

/-! # Votes make the gate reliable (Proposition 8.4) -/

noncomputable section
namespace Homomorphic
open Complexity Cryptography

/-- Without encryption, `d` rounds of recomputing all the wires evaluate a circuit of depth `d`. -/
theorem iterate_layer {m d : ℕ} {C : Program m} (depth : C.DepthAtMost d) (x : Str m) :
    (layer C.2 id)^[d] (initial x id) (C.2.out ()) = C.run x () := by
  obtain ⟨level, higher⟩ := depth
  suffices right : ∀ (j : ℕ) v, (∀ g, v = .inr (.inr g) → level g < j) →
      (layer C.2 id)^[j] (initial x id) v = v.elim x (Sum.elim id (C.2.value x)) from right d _ fun g _ => (level g).2
  intro j
  induction j with
  | zero =>
    rintro (i | b | g) low
    exacts [rfl, rfl, absurd (low g rfl) (Nat.not_lt_zero _)]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rintro (i | b | g) low
    · exact ih (.inl i) (by simp)
    · exact ih (.inr (.inl b)) (by simp)
    have read (v) (wire : C.2.left g = v ∨ C.2.right g = v) : (layer C.2 id)^[j] (initial x id) (source g v) =
        v.elim x (Sum.elim id fun g' => if g' < g then C.2.value x g' else 0) := by
      rcases v with i | b | g'
      · exact ih (.inl i) (by simp)
      · exact ih (.inr (.inl b)) (by simp)
      simp only [source, Sum.elim_inr]
      split_ifs with earlier
      · exact ih _ (by rintro _ ⟨⟩; exact Nat.lt_of_lt_of_le (higher g g' earlier wire) (Nat.le_of_lt_succ (low g rfl)))
      · exact ih _ (by simp)
    rw [Sum.elim_inr, Sum.elim_inr, Gates.value]
    exact congrArg₂ (C.2.op g) (read _ (.inl rfl)) (read _ (.inr rfl))

namespace Unreliable.Errs
variable {K Copy Public Secret Tables : Type} {U : Unreliable K Copy Public Secret Tables} {R w d : ℕ}
  {W : Gates (Ballot R) Unit w} {δ : ℝ}

/-- **Fresh ciphertexts.** -/
theorem fresh (errs : U.Errs δ) (keys : Fin R → K) (x : F2) :
    ((Law.pi fun r => U.publish (keys r)).ex fun E => (Law.pi fun r => U.encrypt (E r) x).pr fun c => U.plaintext keys c ≠ x) ≤
      (3 / 5) ^ R := by
  have := pr_majority_ne_le _ (fun r => U.value (keys r)) x fun r => errs.encrypt (keys r) x
  rwa [Law.pi_bind, Fintype.card_fin] at this

variable [Zero K]

/-- **One gate.** Each copy of the output is wrong with probability at most `1/10`, however many copies of the inputs are wrong,
and the copies err independently. -/
theorem applyGate (errs : U.Errs δ) (voter : IsVoter W) (small : w * δ ≤ 1 / 10) (keys : Fin R → K) (σ : Fin R → Fin w → Secret)
    (g : F2 → F2 → F2) (c' c'' : Fin R → Copy) :
    ((U.levelTables W keys σ).pr fun T =>
      U.plaintext (U.nextKeys W σ keys) (U.applyGate W T g c' c'') ≠ g (U.plaintext keys c') (U.plaintext keys c'')) ≤
        (3 / 5) ^ R := by
  refine (pr_majority_ne_le _ (fun r T => U.value (U.nextKeys W σ keys r)
    (U.evalCircuit W T (ballot c' c'' fun a b => U.const (g a b)))) _ fun r => ?_).trans_eq (by simp)
  have values : (fun i => U.value (ballot keys keys (fun _ _ => 0) i) (ballot c' c'' (fun a b => U.const (g a b)) i)) =
      ballot (fun r => U.value (keys r) (c' r)) (fun r => U.value (keys r) (c'' r)) g :=
    funext fun | .inl (.inl _) | .inl (.inr _) => rfl | .inr _ => errs.const _ _
  have copy := (errs.circuit W (ballot keys keys fun _ _ => 0) (σ r) (ballot c' c'' fun a b => U.const (g a b))).trans small
  rwa [values, voter] at copy

/-- **All levels.** The ciphertexts that enter a level are independent of its tables. -/
theorem evaluate (errs : U.Errs δ) (voter : IsVoter W) (pos : 0 < R) (small : w * δ ≤ 1 / 10) (first : Fin R → K)
    (σ : Fin d → Fin R → Fin w → Secret) {m : ℕ} {C : Program m} (depth : C.DepthAtMost d) (c : Fin m → Fin R → Copy) :
    ((Law.pi fun j : Fin d => U.levelTables W (U.levelKeys W first σ j j.2.le) (σ j)).pr fun T =>
      U.plaintext (U.levelKeys W first σ d le_rfl) (U.evaluate W T C.2 c) ≠ C.run (fun i => U.plaintext first (c i)) ()) ≤
        d * ((C.size + 2) * (3 / 5) ^ R) := by
  refine le_trans (Law.pr_mono _ fun T wrong => ?_)
    (pr_scan_le (X := fun _ => Wire (Fin m) C.1 → Fin R → Copy) _ (fun _ T => layer C.2 (U.applyGate W T))
      (initial c fun b _ => U.const b) (fun j le wires => ∀ v, U.plaintext (U.levelKeys W first σ j le) (wires v) =
        (layer C.2 id)^[j] (initial (fun i => U.plaintext first (c i)) id) v) ?_ (fun j wires right => ?_) d le_rfl)
  · exact fun right => wrong ((right _).trans (iterate_layer depth _))
  · have constant (b) : U.plaintext first (fun _ => U.const b) = b := by
      rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [plaintext, errs.const, majority, pos]
    rintro (i | b | g)
    exacts [rfl, constant b, constant 0]
  simp only [not_forall, Function.iterate_succ_apply', ← funext right]
  refine (Law.pr_exists_le_card_mul_const (p := (3 / 5) ^ R) _ fun v => ?_).trans_eq (by simp [Program.size]; ring)
  rcases v with i | b | g
  exacts [errs.applyGate voter small _ _ (fun a _ => a) _ _, errs.applyGate voter small _ _ (fun a _ => a) _ _,
    errs.applyGate voter small _ _ (C.2.op g) _ _]

variable [Finite K] [Finite Secret] [Nonempty Secret]

/-- **Proposition 8.4** for fresh ciphertexts. -/
theorem correct (errs : U.Errs δ) : (U.leveled W d).Correct ((3 / 5) ^ R) := fun x => by
  simp only [leveled, Encryption.error, Law.ex_bind, Law.ex_map, Law.pr_map, ite_true, Law.ex_const, ne_eq, Option.some.injEq]
  exact Law.ex_le_const _ fun first => errs.fresh first x

/-- **Proposition 8.4.** -/
theorem evaluates (errs : U.Errs δ) (voter : IsVoter W) (pos : 0 < R) (small : w * δ ≤ 1 / 10) (S : ℕ) :
    (U.leveled W d).Evaluates d S ((d + 1) * (S + 2) * (3 / 5) ^ R) := by
  intro m C depth size x
  simp only [leveled, Law.ex_bind, Law.ex_map, Law.pi_map, Law.pr_map, one_ne_zero, ite_false, ne_eq, Option.some.injEq]
  refine Law.ex_le_const _ fun first => Law.ex_le_const _ fun σ => ?_
  let inputs := (Law.pi fun r => U.publish (first r)).bind fun E => Law.pi fun i => Law.pi fun r => U.encrypt (E r) (x i)
  have fresh : (inputs.pr fun c => ∃ i, U.plaintext first (c i) ≠ x i) ≤ Fintype.card (Fin m) * (3 / 5) ^ R :=
    Law.pr_exists_le_card_mul_const _ fun i => le_of_eq_of_le ((Law.pr_bind _ _ _).trans (Law.ex_congr _ fun E =>
      Law.pr_pi_apply (fun i => Law.pi fun r => U.encrypt (E r) (x i)) i fun c => U.plaintext first c ≠ x i)) (errs.fresh first (x i))
  calc _ = inputs.ex fun c => (Law.pi fun j : Fin d => U.levelTables W (U.levelKeys W first σ j j.2.le) (σ j)).pr fun T =>
          U.plaintext (U.levelKeys W first σ d le_rfl) (U.evaluate W T C.2 c) ≠ C.run x () := by
        rw [Law.ex_bind]
        exact Law.ex_congr _ fun E => Law.ex_comm _ _ _
    _ ≤ d * ((C.size + 2) * (3 / 5) ^ R) + inputs.pr fun c => ∃ i, U.plaintext first (c i) ≠ x i := by
        refine Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _) fun c right => ?_
        obtain rfl : (fun i => U.plaintext first (c i)) = x := funext (by simpa using right)
        exact errs.evaluate voter pos small first σ depth c
    _ ≤ d * ((S + 2) * (3 / 5) ^ R) + (S + 2) * (3 / 5) ^ R := by
        refine add_le_add (by gcongr) (fresh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
        rw [Fintype.card_fin]
        exact_mod_cast (Nat.le_add_right _ _).trans (size.trans (Nat.le_add_right _ 2))
    _ = _ := by ring

end Unreliable.Errs
end Homomorphic
