import Vrf.Qrom.Witness.NormalBias
/-! # Witnesses for one-shot signatures -/
noncomputable section
namespace Vrf.Qrom.Normal.Witness
open Classical Vrf.Core Function Vrf.Math
open Quantum (Tabled Attacker Tree Code)
open Common hiding right map_bind
open scoped ENNReal
open OneShot
section
variable (M : Type)
/-- A verifier that accepts everything, and one whose key is the message. -/
@[reducible] def lax : Signature Empty Nothing M := ⟨Unit, Unit, fun _ _ _ => pure true⟩
@[reducible] def tied : Signature Empty Nothing M := ⟨M, Unit, fun k m _ => pure (decide (k = m))⟩
/-- A token that keeps the first message signed (inl), and tells whether a message is that one (inr). -/
def token : Env (M ⊕ M) fun _ => Bool := ⟨Option M, .pure none, fun
  | .inl m, s => .pure (true, some (s.getD m))
  | .inr m, s => .pure (decide (s = some m), s)⟩
@[reducible] def sealed : Signature (M ⊕ M) (fun _ => Bool) M := ⟨Unit, Unit, fun _ m _ => call (.inr m)⟩
def signer : Unit → Prog _ (sealed M).Asks Unit := fun _ => do
  let m ← right (call (R := fun _ => M) ()); (fun _ => ()) <$> left (call (R := fun _ => Bool) (.inl m))
variable {M}
/-- A scheme with the one value v. -/
@[reducible] def rigid (X : Type) (v : M) : Scheme (M ⊕ M) fun _ => Bool :=
  { PK := Unit, In := X, Out := M, Proof := Unit, SK := Unit, Aux := Unit, Leak := Unit, keygen := pure ((), ()),
    eval := fun _ _ _ => pure (some v), verify := fun _ _ _ => pure (some v), prove := fun _ _ _ _ => pure ((some (), ()), ()) }
end
/-- A signer that sends no key does not sign, and neither no output nor one message twice is a pair of signatures. -/
def Unsigned : Prop := ∀ (Q M : Type) (R : Q → Type) (Γ : Signature Q R M) E, (∀ pick σ, Γ.signs E pick (fun _ => pure σ) = 0) ∧
  Γ.twice E (fun _ => pure none) = 0 ∧ ∀ k m σ σ', Γ.twice E (fun _ => pure (some (k, (m, σ), m, σ'))) = 0
/-- If all is accepted, both games are won. If the key is the message, nobody signs twice, and the first key alone counts. -/
def Signed : Prop := ∀ (M : Type),
  (∀ pick, (lax M).signs .closed pick (fun _ => (fun _ => ()) <$> right (call (R := fun _ => M) ())) = 1) ∧
  (∀ m m', m ≠ m' → (lax M).twice .closed (fun _ => pure (some ((), (m, ()), m', ()))) = 1) ∧ (∀ B, (tied M).twice .closed B = 0) ∧
  ∀ pick k k', (tied M).signs .closed pick (fun _ => do
    let _ ← right (call (R := fun _ => M) k); (fun _ => ()) <$> right (call (R := fun _ => M) k')) = (pick k k).toReal
/-- With a token, a signer always signs and nobody signs twice. A token is no table, so it stands in for the quantum signer. -/
def Tokens : Prop := ∀ (M : Type) [Nonempty M], (∀ pick, (sealed M).signs (token M) pick (signer M) = 1) ∧
  (∀ B, (sealed M).twice (token M) B = 0) ∧ ¬ Tabled (token M) all
/-- There the wide verifier has no fork of values, part (f) allows 1/2, and the owner reaches 255/256 with eight hashes. -/
def FullBias : Prop := ∀ (X : Type) (χ : PMF (Fin 1 → X)), let S := rigid X (0 : Fin 8); let Γ := sealed (Fin 8)
  let V := ((OneShot.wide S Γ).hashed Bool).toVerifier; let want : V.Fixed 1 Unit → (Fin 1 → Option Bool) → Prop := fun _ y => ∃ u ∈ y 0, u ∈ ({true} : Set Bool)
  let A := (OneShot.owner S Γ Bool {true} 0 (List.finRange 8)).run (signer _); let E := world (token (Fin 8)) _ (unif Bool)
  (∀ B, (OneShot.wide S Γ).forks (token _) B = 0) ∧ V.allowed E χ want A (unif Bool) ≤ 1 / 2 ∧ 255 / 256 ≤ V.steers E χ want A
/-- On tables, a verifier that accepts all signatures meets the premises on owners with a positive bound, and the term for two
signatures is needed: it is 1 at a fork under a key of the second kind. -/
def OnTables : Prop := ∀ (X : Type) [Fintype X] (x : X), let S := toy X Bool; let Γ := lax Bool
  let A (_ : Unit) := pure (f := Prog _ (Hash Nothing (Point (OneShot.wide S Γ).toVerifier) Bool)) ((Sum.inr (), x, Sum.inr (true, ())), Sum.inr (false, ()))
  Counted Sum.isLeft onHash 0 0 0 2 ((OneShot.owner S Γ Bool {true} true [true, false]).run
    (fun _ => (fun _ => ()) <$> right (call (R := fun _ => Bool) ())) ()) ∧
  1 - 0 - (1 - 1 / 2) ^ 2 - 1 / 2 - √(work (0 * 0) 0 2 * (1 / 128)) = 1 / 8 ∧
  ((OneShot.wide S Γ).hashed Bool).forks (world .closed _ (unif Bool)) A = 1 / 2 ∧
  S.forks .closed ((holding (unif Bool) (first S Γ (((), x, true), true))).run A) = 0 ∧ Γ.twice .closed ((holding (unif Bool) (second S Γ)).run A) = 1
def ShotClaim : Prop := Unsigned ∧ Signed ∧ Tokens ∧ FullBias ∧ OnTables

theorem unsigned : Unsigned := fun _ _ _ Γ E =>
  ⟨fun _ _ => zero_of E id, zero_of E id, fun k m σ σ' => zero_of E (lv_all (p := Γ.verify k m σ) fun _ =>
    lv_all (p := Γ.verify k m σ') fun _ h => h.1 rfl)⟩
theorem signed : Signed := fun M => by
  refine ⟨fun _ => one_of _ fun _ => rfl, fun _ _ h => one_of _ ⟨h, rfl, rfl⟩, fun B => zero_of _ (lv_all ?_), fun pick k k' => ?_⟩
  · rintro (_ | c)
    exacts [id, fun h => h.1 ((of_decide_eq_true h.2.1).symm.trans (of_decide_eq_true h.2.2))]
  · rw [Signature.signs, Env.Pr, Env.closed, Env.law_fixed, ← mean_ind_true, ← mean_ind_eq]
    exact congrArg _ ((mean_bind ..).trans (congrArg _ (funext fun m => (mean_pure ..).trans (ind_congr (by simp [eq_comm])))))
section
variable {M α : Type} {s : Option M}
/-- The chance of a program from a state of the token. -/
def tk (p : Prog (M ⊕ M) (fun _ => Bool) Prop) (s : Option M) : ℝ≥0∞ := mean (lawWith (token M).answer p s) fun r => ind r.1
theorem tk_sign {m k} : tk (.ask (.inl m) k) s = tk (k true) (some (s.getD m)) := (mean_bind ..).trans (mean_pure ..)
theorem tk_test {m k c} (h : ∀ b : Bool, (b ↔ s = some m) → tk (k b) s = c) : tk (.ask (.inr m) k) s = c :=
  (mean_bind ..).trans ((mean_pure ..).trans (h _ (by simp)))
theorem tk_end {a} : tk (.ret a) s = ind a := mean_pure ..
theorem token_zero (B : Prog _ (fun _ => Bool) α) {f : α → Prog _ (fun _ => Bool) Prop} (h : ∀ a s, tk (f a) s = 0) :
    (token M).Pr (B >>= f) = 0 := by
  unfold tk at h
  rw [Env.pr_eq_mean]; simp only [mean_lawWith_seq]
  exact (congrArg _ (mean_all fun _ => mean_all fun _ => h _ _)).trans ENNReal.toReal_zero
end
theorem tokens : Tokens := fun M ⟨m⟩ => by
  refine ⟨fun pick => ?_, fun B => token_zero _ ?_, fun h => ?_⟩
  · refine (Env.pr_eq_mean ..).trans ((congrArg _ ((mean_pure none (tk _)).trans ?_)).trans ENNReal.toReal_one)
    refine (mean_bind ..).trans (mean_all fun m => ?_)
    exact (tk_sign (m := m) (s := none)).trans (tk_test fun b e => tk_end.trans (ind_pos (e.2 rfl)))
  · rintro (_ | c) s
    · exact tk_end.trans ind_false
    · exact tk_test fun b e => tk_test fun b' e' => tk_end.trans (ind_neg fun h =>
        h.1 (Option.some.inj ((e.1 h.2.1).symm.trans (e'.1 h.2.2))))
  · have := mix_eq h (p := call (.inr m)) (p' := call (.inl m) >>= fun _ => call (.inr m)) fun _ => rfl
    simpa [Env.law, token, lawWith, call, PMF.pure_map, Prog.bind_eq, Prog.bind] using congrArg (· true) this
theorem fullBias : FullBias := fun X χ => by
  have := OneShot.biased _ Bool _ (rigid X (0 : Fin 8)) (sealed _) (unif Bool) (token _) {true} 0 (List.finRange 8) χ 0
  have p : mass (unif Bool) {true} = 1 / 2 := (mass_eq _ (· = true)).trans (by rw [half]; exact half_real)
  rw [p] at this
  refine ⟨fun B => token_zero _ ?_, this.1 _, le_trans (by rw [List.length_finRange]; norm_num) (this.2.1 _ (List.nodup_finRange 8) fun pick => by
    rw [(tokens _).1]; norm_num)⟩
  rintro ⟨⟨_ | _, x, _ | p⟩, _ | p'⟩ s
  case inr.inr.inr =>
    refine tk_test fun b e => tk_test fun b' e' => tk_end.trans (ind_neg ?_)
    cases b <;> cases b' <;> simp_all
  all_goals first
    | exact tk_end.trans (ind_neg (by simp))
    | exact tk_test fun b e => tk_end.trans (ind_neg (by simp))
theorem onTables : OnTables := fun X _ x => by
  refine ⟨.classical ⟨Nat.zero_le _, fun xs => ⟨one_le_two, fun y => ?_⟩⟩,
    by rw [Real.sqrt_eq_iff_mul_self_eq (y := 1 / 8) (by simp [work]) (by norm_num) |>.2 (by norm_num [work])]; norm_num,
    (pr_lz _).trans ((congrArg _ ((lz_new rfl).trans (mean_all fun y => (lz_new (by simp)).trans
      ((congrArg _ (funext fun u => lz_end.trans (ind_congr (by simp)))).trans (other y))))).trans (by norm_num)),
    zero_of _ fun h => h.2.2 rfl, one_of _ ⟨nofun, rfl, rfl⟩⟩
  refine Hop.calls_add (n := 1) (m := 0) (Hop.calls_add (n := 1) (m := 0) (Hop.calls_add (n := 1) (m := 0) (Proof.calls_left.2 ?_)
    fun _ => trivial) fun _ => trivial) fun _ => trivial
  exact @Hop.calls_ite _ _ _ _ _ _ _ _ (_) trivial ⟨le_rfl, fun _ => @Hop.calls_ite _ _ _ _ _ _ _ _ (_) trivial trivial⟩
theorem shotClaim : ShotClaim := ⟨unsigned, signed, tokens, fullBias, onTables⟩
instance {Q M : Type} {R : Q → Type} : Nonempty (Signature Q R M) := ⟨⟨Unit, Unit, fun _ _ _ => pure true⟩⟩
end Vrf.Qrom.Normal.Witness
