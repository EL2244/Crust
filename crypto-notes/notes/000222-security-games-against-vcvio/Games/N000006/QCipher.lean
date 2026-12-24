import Faest.QProof.IcmAll
import Games.Layer.Quantum
import Games.N000006.Assumptions
import Games.N000006.QFaest
/-! Note 000006: forgers with complex amplitudes that also call an ideal cipher, classically or in superposition. -/
open Sylvanite Sylvanite.Quantum Faest Faest.Ctx Matrix
namespace Games.N000006
variable {κ n m N : ℕ} {M : Reg Query} {α Y : Type} {RY : Y → Type}

/-- A call in superposition: the basis state `w` holds the call `c w`, and the answer `y` moves it to `put y w`. -/
structure Super (κ n : ℕ) (W : Type) where
  c : W → CipherQ κ n
  put : BitVec n → W → W
  keeps : ∀ y w, c (put y w) = c w ∧ put y (put y w) = w

/-- The permutation of the basis states under the cipher `E`. -/
def Super.perm {W} (s : Super κ n W) (E : Cipher κ n) : Equiv.Perm W :=
  Function.Involutive.toPerm (fun w => s.put (E.answer (s.c w)) w) fun w => by simp only [(s.keeps _ w).1, (s.keeps _ w).2]

abbrev CipherCalls (κ n : ℕ) (W Y : Type) := Y ⊕ CipherQ κ n ⊕ Super κ n W
abbrev Answers (κ n : ℕ) (W : Type) (RY : Y → Type) : CipherCalls κ n W Y → Type := SumR RY (SumR (fun _ => BitVec n) fun _ => Unit)

/-- The program of note 000005 in which `E` answers the calls. A call in superposition is the unitary that permutes the basis. -/
noncomputable def under (E : Cipher κ n) (c : QDice m M (CipherCalls κ n M.W Y) (Answers κ n M.W RY) α) : QDice m M Y RY α :=
  c.lift (S := ⟨_, SumR OpR (Answers κ n M.W RY)⟩) (S' := ⟨_, SumR OpR RY⟩) fun
    | .inl op => .query (.inl op) .pure
    | .inr (.inl y) => .query (.inr y) .pure
    | .inr (.inr (.inl x)) => .pure (E.answer x)
    | .inr (.inr (.inr s)) => .query (.inl (.act (unitary ((s.perm E).permMatrix ℂ) (by
        rw [conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one])))) fun _ => .pure ()

/-- The same calls as the note names them. -/
noncomputable def named : ∀ x : CipherCalls κ n M.W Y, Prog (Sig.qcipher ⟨Y, RY⟩ κ n (dim M N)) (Answers κ n M.W RY x)
  | .inl y => .query (.ask y) .pure
  | .inr (.inl x) => .query (.call x) .pure
  | .inr (.inr s) => .query (.super ⟨fun j => s.c ((idx M N).symm j).1.1, fun y j => let b := (idx M N).symm j; idx M N ((s.put y b.1.1, b.1.2), b.2),
      fun y j => by simp [s.keeps]⟩) .pure

theorem given_near (E : Cipher κ n) (δ U) (p : QProg ⟨_, Answers κ n M.W RY⟩ m (dim M N) α) :
    ((near δ U p).lift (S := ⟨_, Answers κ n M.W RY⟩) named).given E = near δ U ((p.lift (S := ⟨_, Answers κ n M.W RY⟩) named).given E) := by
  unfold near; split <;> rfl

/-- One rational form serves all ciphers. -/
theorem given_follows (E : Cipher κ n) (hash) {c : QDice m M (CipherCalls κ n M.W Y) (Answers κ n M.W RY) α} (hc : Plain N c) {ε} (hε : 0 < ε) :
    Follows hash (under E c) (((approx N c ε).lift (S := ⟨_, Answers κ n M.W RY⟩) named).given E) ε := fun σ h J hro H => by
  rw [approx, given_near]
  refine Near.prepared hε ?_
  replace hε := half_pos hε
  generalize ε / 2 = ε at hε
  induction c generalizing ε with
  | pure a => exact .pure hε.le a
  | unif n k ih => exact .unif fun i => ih i (hc i) _ hε
  | query x k ih =>
    rcases x with (I | q) | y | x | s
    · have branches (p : Fin I.n → QProg ⟨_, Answers κ n M.W RY⟩ m (dim M N) α) (last l) :
          ((branch N (fun i : Fin I.n => Fin.ofNat _ i) p last l).lift (S := ⟨_, Answers κ n M.W RY⟩) named).given E =
            branch N (fun i : Fin I.n => Fin.ofNat _ i) (fun i => ((p i).lift (S := ⟨_, Answers κ n M.W RY⟩) named).given E)
              ((last.lift (S := ⟨_, Answers κ n M.W RY⟩) named).given E) l := by
        induction l with
        | nil => rfl
        | cons i l ih => exact congrArg (QProg.measure _) (funext fun r => by cases r; exacts [ih, rfl])
      rw [steps, given_near, branches]
      exact .act hε hc.1 _ fun i => ih i (hc.2 i) _ (half_pos hε)
    · rw [steps, dif_pos hc.1]; exact .query hro hc.1 (ih () hc.2 _ hε)
    · exact .ask fun r => ih r (hc r) _ hε
    · exact ih _ (hc _) _ hε
    · intro ψ t
      have one := (unitary ((s.perm E).permMatrix ℂ) (by rw [conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one])).sum_sq ψ.1
      erw [play_act, Fin.sum_univ_one]
      erw [Fin.sum_univ_one, ψ.2] at one
      erw [one, one_mul]
      refine (congrArg (|· - _|) ?_).trans_le (ih () (hc ()) _ hε (Quantum.normalize ((s.perm E).permMatrix ℂ *ᵥ ψ.1) ψ) t)
      have e := emb_normalize (N := N) ((s.perm E).permMatrix ℂ *ᵥ ψ.1) ψ
      erw [one] at e
      simp only [Real.sqrt_one, one_mul] at e
      have : app (fun i w => ((if w = idx M N ((s.put (E.answer (s.c ((idx M N).symm i).1.1)) ((idx M N).symm i).1.1, ((idx M N).symm i).1.2),
          ((idx M N).symm i).2) then 1 else 0 : ℚ) : ℝ)) (emb N ψ.1) = emb N ((s.perm E).permMatrix ℂ *ᵥ ψ.1) := by
        funext j; obtain ⟨⟨⟨w, b⟩, a⟩, rfl⟩ := (idx M N).surjective j
        simp only [app, apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          emb, pack, Equiv.symm_apply_apply, permMatrix_mulVec]
        split <;> rfl
      exact congrArg₂ (form H _) (this.trans e) (this.trans e)

theorem qbind_pure {S : Faest.Sig} {d} (p : QProg S m d α) : p.bind .pure = p := by induction p <;> simp only [QProg.bind, *]

variable (C : Ctx) (det : Bool) (N)

/-- Forgers with complex amplitudes that call the hashes, the signer and the cipher. -/
abbrev QCipherForger (M : Reg Query) := PK C.P → QDice C.P.M M (CipherCalls C.P.lam 128 M.W (Std C).Q) (Answers C.P.lam 128 M.W (Std C).R) (Bits × Option Bits)

/-- The rational form, as a forger of the note. -/
noncomputable def rationalIdeal (A : QCipherForger C M) (ε : ℝ) : C.QIForger := ⟨dim M N, fun pk =>
  (((approx N (A pk) ε).lift (S := ⟨_, Answers C.P.lam 128 M.W (Std C).R⟩) named).lift (S := (Std C).qcipher ..) (S' := C.WSig.qcipher ..) fun
    | .ask (.inl q) => .query (.ask (.ro q)) .pure
    | .ask (.inr m) => .query (.ask (.sign m)) .pure
    | .call x => .query (.call x) .pure
    | .super s => .query (.super s) .pure).bind fun o => .pure (o.1, o.2.getD [])⟩

/-- The standard game over a uniform family of permutations, which the PRG of the scheme uses and the forger can call. -/
noncomputable def qIdealWins (strong : Bool) (A : QCipherForger C M) : ℝ :=
  (((idealCipher C.Key (BitVec 128)).bind fun π =>
    let E : C.Ciph := ⟨fun k => π k, fun k => (π k).symm⟩
    let X := scheme (C.withE E) det
    rom (unif _) ((if strong then X.suf else X.euf) (meaning (C.withE E) fun pk => under E (A pk)))) true).toReal

/-- The forger wins it as often as its rational form wins the note's game, up to `ε`. -/
theorem qIdeal_near (A : QCipherForger C M) (hA : ∀ pk, Plain N (A pk)) {ε : ℝ} (hε : 0 < ε) :
    |((rationalIdeal N C A ε).avg fun D B => if det then D.advQEUFDet 0 B else D.advQEUF B : ℚ) - qIdealWins C det false A| ≤ ε ∧
    |((rationalIdeal N C A ε).avg fun D B => if det then D.advQSUFDet 0 B else D.advQSUF B : ℚ) - qIdealWins C det true A| ≤ ε := by
  have e (E : C.Ciph) : (rationalIdeal N C A ε).given E = wired (C.withE E) fun pk =>
      ((approx N (A pk) ε).lift (S := ⟨_, Answers C.P.lam 128 M.W (Std C).R⟩) named).given E := by
    refine congrArg (QForger.mk _) (funext fun pk => ?_)
    simp only [rationalIdeal]
    generalize (approx N (A pk) ε).lift (S := ⟨_, Answers C.P.lam 128 M.W (Std C).R⟩) named = p
    induction p with
    | query x k ih => rcases x with (q | m) | x | s <;> first | exact congrArg _ (funext ih) | exact ih _ | exact congrArg _ (ih _)
    | pure => rfl
    | unif _ _ ih | measure _ _ ih => exact congrArg _ (funext ih)
    | gate _ _ _ ih | qquery _ _ _ _ ih => exact congrArg _ ih
  have mean (f : C.Ciph → ℚ) (g : C.Ciph → PMF Bool) (h : ∀ E, |f E - (g E true).toReal| ≤ ε) : |(icm f : ℚ) -
      (((idealCipher C.Key (BitVec 128)).bind fun π => g ⟨fun k => π k, fun k => (π k).symm⟩) true).toReal| ≤ ε := by
    have lawful (p : Prog Sig.empty C.Ciph) : |(p.expect f : ℚ) - ((law p).bind g true).toReal| ≤ ε := by
      induction p with
      | pure E => rw [law_pure, PMF.pure_bind]; exact h E
      | query q => exact nomatch q
      | unif j k ih =>
        rw [law_unif, PMF.bind_bind, unif_toReal, Prog.expect, sumFin_eq]; push_cast
        exact avg_near ih
    have := lawful (Faest.idealCipher ..)
    rwa [N000008.cipher_eq', PMF.bind_map] at this
  have h (E : C.Ciph) := wired_near (C.withE E) det (fun pk => under E (A pk)) _ fun pk => given_follows E _ (hA pk) hε
  simp only [QIForger.avg, qIdealWins, e, if_true, Bool.false_eq_true, if_false]
  exact ⟨mean _ (fun E => rom (unif _) ((scheme (C.withE E) det).euf (meaning (C.withE E) fun pk => under E (A pk)))) fun E => (h E).1,
    mean _ (fun E => rom (unif _) ((scheme (C.withE E) det).suf (meaning (C.withE E) fun pk => under E (A pk)))) fun E => (h E).2⟩

/-- At most `q` hash queries in all, `qs` signing queries, `q` cipher calls in superposition and `c` classical ones. -/
def QBudget (A : QCipherForger C M) (q qs c : ℕ) : Prop := ∀ pk,
  (dice (A pk)).Cost (weight 1 (Sum.elim hashes fun _ => 0)) q ∧ (dice (A pk)).Cost (weight 0 (Sum.elim signs fun _ => 0)) qs ∧
  (dice (A pk)).Cost (weight 0 (Sum.elim (fun _ => 0) signs)) q ∧ (dice (A pk)).Cost (weight 0 (Sum.elim (fun _ => 0) hashes)) c

/-- The rational form keeps these budgets. -/
theorem rationalIdeal_bounded (A : QCipherForger C M) {q qs} (h : QBudget C A q qs (q * q + C.work 0 qs)) (ε) : (rationalIdeal N C A ε).Bounded q qs := fun pk => by
  have one (w w' a v n) (ha : ∀ x, (w' x).toNat ≤ a) (h : (dice (A pk)).Cost (weight a v) n)
      (hv : ∀ x, (∀ y, x = .inl (.inl y) → (w (.ask (.ro y))).toNat ≤ v x) ∧ (∀ y, x = .inl (.inr y) → (w (.ask (.sign y))).toNat ≤ v x) ∧
        (∀ y z, x = .inr (.inl y) → (w (.call z)).toNat ≤ v x) ∧ ∀ y z, x = .inr (.inr y) → (w (.super z)).toNat ≤ v x) :
      ((rationalIdeal N C A ε).run pk).AtMost (S := C.WSig.qcipher ..) w w' n := by
    refine qAtMost_lift (S := (Std C).qcipher ..) (S' := C.WSig.qcipher ..)
      (fun | .ask (.inl q) => .ask (.ro q) | .ask (.inr m) => .ask (.sign m) | .call x => .call x | .super s => .super s) _
      (fun | .ask (.inl _) | .ask (.inr _) | .call _ | .super _ => id) (by rintro ((_ | _) | _ | _) <;> rfl) w w' _ _ n ?_
    rw [← qbind_pure (QProg.lift ..)]
    refine qAtMost_lift (S := ⟨_, Answers C.P.lam 128 M.W (Std C).R⟩) (S' := (Std C).qcipher ..)
      (fun | .inl y => .ask y | .inr (.inl x) => .call x | .inr (.inr s) => .super _) _
      (fun | .inl _ | .inr (.inl _) | .inr (.inr _) => id) (by rintro (_ | _ | _) <;> rfl) _ w' id _ n (atMost_near _ _ (atMost_steps _ _ a ha v ?_ _ _ _ h))
    rintro ((y | y) | y | y)
    exacts [(hv _).1 _ rfl, (hv _).2.1 _ rfl, (hv _).2.2.1 _ _ rfl, (hv _).2.2.2 _ _ rfl]
  refine ⟨fun t => qAtMost_mono (one _ _ 1 _ _ (fun _ => Bool.toNat_le _) (h pk).1 ?_) (by cases t <;> simp [qBudget]), one _ _ 0 _ _ (fun _ => le_rfl) (h pk).2.1 ?_,
    one _ _ 0 _ _ (fun _ => le_rfl) (h pk).2.2.1 ?_, one _ _ 0 _ _ (fun _ => le_rfl) (h pk).2.2.2 ?_⟩ <;>
    refine fun x => ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> subst x <;> first | exact le_rfl | exact Bool.toNat_le _

/-- The note's figures over an ideal cipher hold for such forgers up to `ε`, under its hypotheses on the reductions of the rational form. -/
theorem qIdeal_rows (r) (hr : r ∈ qRows) (hp : r.prp = false) (s : ParamSet) (T : Tables s.params) (b : Bool) :
    let C := faest s T b
    C.TablesOK → ∀ e, r.logQ C.P.lam = some e → ∀ A : QCipherForger C M, (∀ pk, Plain N (A pk)) →
    QBudget C A (2 ^ e) (2 ^ r.lqs) (2 ^ e * 2 ^ e + C.work 0 (2 ^ r.lqs)) → ∀ ε : ℝ, 0 < ε → ∀ strong : Bool,
    let B := rationalIdeal N C A ε
    let a := r.adv r.lf C.P.lam (2 ^ e)
    let fin := if strong then Ctx.finSuf else Ctx.finEuf
    (r.game = .rand → B.prg r.eta Ctx.famRand fin ≤ a → B.prg r.eta (fun D B => D.famPick B (2 ^ e)) Ctx.finBit ≤ a →
      qIdealWins C false strong A ≤ ε + r.target C.P.lam) ∧
    (r.game = .det → B.prg r.eta Ctx.famPunct fin ≤ a → B.prg r.eta Ctx.famFind Ctx.finBit ≤ a → qIdealWins C true strong A ≤ ε + r.target C.P.lam) := by
  intro C hT e he A hA hB ε hε strong B a fin
  have h₁ := qLevelsIdeal.1 r hr hp s T b hT e he B (rationalIdeal_bounded N C A hB ε)
  have h₂ := qLevelsIdeal.2 r hr hp s T b hT e he B (rationalIdeal_bounded N C A hB ε)
  have n₁ := qIdeal_near N C false A hA hε
  have n₂ := qIdeal_near N C true A hA hε
  have zero (l) : ofBits l [] = 0 := by
    refine congrArg (BitVec.ofNat l) (?_ : Nat.rec 0 _ l = 0)
    clear * -
    induction l with
    | zero => rfl
    | succ l ih => exact ih
  simp only [abs_le, if_true, Bool.false_eq_true, if_false] at n₁ n₂
  refine ⟨fun g x y => ?_, fun g x y => ?_⟩ <;> simp only [g] at h₁ h₂ <;> cases strong
  · linarith [n₁.1.1, (Rat.cast_le (K := ℝ)).2 (h₁ x y)]
  · linarith [n₁.2.1, (Rat.cast_le (K := ℝ)).2 (h₂ x y)]
  · linarith [n₂.1.1, show ((B.avg fun D B => D.advQEUFDet 0 B : ℚ) : ℝ) ≤ (r.target C.P.lam : ℚ) from Rat.cast_le.2 (by simpa only [zero] using h₁ x y [])]
  · linarith [n₂.2.1, show ((B.avg fun D B => D.advQSUFDet 0 B : ℚ) : ℝ) ≤ (r.target C.P.lam : ℚ) from Rat.cast_le.2 (by simpa only [zero] using h₂ x y [])]

end Games.N000006
