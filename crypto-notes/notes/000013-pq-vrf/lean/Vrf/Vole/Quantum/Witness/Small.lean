import Vrf.Vole.Quantum.Main
import Vrf.Symmetric.Keys.Main
/-! # Small cases that fix the games -/
noncomputable section
namespace Vrf.Vole.QWitness
open Classical Common Qrom Select Function

theorem pr_pure {Q R} (E : Env Q R) (P : Prop) : E.Pr (pure P) = if P then 1 else 0 := Math.pr_pure E P
/-- The attacker wins by an output that is both accepted and untrue. -/
theorem cheats_pin {Q α : Type} {R : Q → Type} (E : Env Q R) (x : α) (ok : α → Bool) (untrue : α → Prop) :
    cheats E (pure x) (fun y => pure (ok y)) untrue = if ok x = true ∧ untrue x then 1 else 0 := (pr_pure E _).trans (by congr)

/-! ## The transcript must be read -/
abbrev B := ZMod 2
/-- The point g 0 + g 1 is lucky. So one point is lucky on each table, and each point on half of its answers. -/
def moving : Select.Chain (fun _ : B => B) B (J := 0) fun _ => Unit := ⟨id, nofun, nofun, nofun, nofun, fun g _ k => k = g 0 + g 1⟩
instance (k) : Fintype (moving.Cell k) := Fintype.subtypeEq k
theorem moving_ok : moving.Ok (fun _ => unif B) Qrom.all (1 / 2) := by
  refine ⟨fun _ => nofun, nofun, fun _ _ _ _ _ => id, fun _ _ _ _ => ⟨rfl, nofun⟩, fun g _ k => ?_⟩
  have e (w) : moving.put g k w = update g k (w ⟨k, rfl⟩) := funext fun z => by
    by_cases h : z = k
    · subst h; rw [update_self]; exact dif_pos rfl
    · rw [update_of_ne h]; exact dif_neg h
  simp only [e]
  rw [← Common.mean_map _ (fun w : (z : moving.Cell k) → B => w ⟨k, rfl⟩) fun v => ind (moving.lucky (update g k v) _ k), tables_eval,
    mean_portion]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [portion, ZMod.card, Nat.cast_ofNat]
  gcongr
  rw [Nat.cast_le_one, Finite.card_le_one_iff_subsingleton]
  refine ⟨fun a b => Subtype.ext ?_⟩
  have := a.2.symm.trans b.2
  revert this
  generalize a.1 = x; generalize b.1 = y
  have two : ∀ k : B, k = 0 ∨ k = 1 := by decide
  rcases two k with rfl | rfl <;> simp [update_of_ne (zero_ne_one' B), update_of_ne (one_ne_zero' B)]
/-- A verifier that reads both points, and one that reads none. Both accept all. -/
def reads (b : Bool) : PublicCoin (fun _ : B => B) Unit B :=
  ⟨fun _ => if b then .ask 0 fun _ => .ask 1 fun _ => .ret true else .ret true, fun _ => True, fun g _ => g 0 + g 1⟩
/-- The premises of Running hold for the first. For the second all hold but sees, and the bound 1/2 fails. -/
theorem sees_needed : (reads true).Ok Qrom.all 2 ∧ (∀ b, (reads b).Forces (fun _ => unif B) fun g y => ∃ k ∈ ({y} : Finset B), moving.lucky g Fin.elim0 k) ∧
    (∀ x, NoDraw ((reads false).verify x) ∧ Law.Calls Qrom.all ((reads false).verify x) 0) ∧
    Core.work 0 0 (0 + 0 + 1 + 0) * max (1 / 2) 0 < (reads false).cheats (fun _ => unif B) .closed (pure ()) := by
  refine ⟨⟨fun _ _ _ => trivial, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩, fun g g' _ _ s => ?_⟩,
    fun _ _ _ _ _ _ => ⟨_, Finset.mem_singleton_self _, rfl⟩, fun _ => ⟨trivial, trivial⟩, ?_⟩
  · obtain ⟨a, s⟩ := seen_ask.1 s
    exact congrArg₂ (· + ·) a (seen_ask.1 s).1
  · refine lt_of_lt_of_eq ?_ (cheats_pin _ () (fun _ => true) fun _ => True).symm
    norm_num [Core.work]

/-- Symmetric.Keys.RowA meets the premise of RunningIdeal, for AES-128 leaves at 2^32 positions. -/
theorem rowA_fits (z z' : Fin (2 ^ 32) → Math.Bits 128) (h : Injective (Sum.elim z z')) (Ω : Type) (τ : PMF Ω) :
    Symmetric.Keys.Even (Symmetric.Keys.ciphers (Unit × Math.Bits 128) _) Symmetric.Keys.cipher τ (fun E _ (c : _ × _ × _) =>
      Symmetric.Keys.Twice fun k => E ((), k) (z c.1) = c.2.1 ∧ E ((), k) (z' c.1) = c.2.2) 3 ((1 : ℕ) / Fintype.card (Math.Bits 128)) :=
  Symmetric.Keys.rowA Ω _ Unit _ _ _ τ (.refl _) (fun _ => ()) z z' 1 le_rfl (by simp [ZMod.card]) (fun p e => by cases h (a₁ := .inl p) (a₂ := .inr p) e)
    le_rfl fun _ x => (Set.ncard_le_one (Set.toFinite _)).2 fun p ⟨_, a⟩ p' ⟨_, b⟩ => by
      rcases a with a | a <;> rcases b with b | b
      exacts [Sum.inl.inj (h (a₁ := .inl p) (a₂ := .inl p') (a.trans b.symm)), (nomatch h (a₁ := .inl p) (a₂ := .inr p') (a.trans b.symm)),
        (nomatch h (a₁ := .inr p) (a₂ := .inl p') (a.trans b.symm)), Sum.inr.inj (h (a₁ := .inr p) (a₂ := .inr p') (a.trans b.symm))]

/-! ## A pinned value -/
/-- The verifier accepts every value. The key false opens both public keys, and the key true opens the public key true. -/
@[reducible] def lax : Core.Verifier Empty fun _ => Unit := ⟨Bool, Unit, Bool, Bool, fun _ _ v => pure (some v)⟩
def pin : Pin lax (Bool × Bool) Bool := ⟨fun c => pure ((c.1, c.2.2), c.2.2), fun _ => pure true, fun x => x = (false, true),
  fun k s => pure (k = true ∨ s = false), fun s _ _ => pure s, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩⟩
/-- The premise holds, each term of the bound is needed, and the true value is not wrong. -/
theorem pinned_terms : pin.Ok ∧ ∃ plain, let T : lax.Truth := ⟨pin.star, plain⟩
    let all3 (c : lax.Claim) := (lax.wrong .closed T fun _ => pure [c], cheats .closed (pin.liar fun _ => pure [c]) pin.check pin.untrue,
      ambiguous pin.twice .closed fun _ => pure [c])
    all3 (false, (), true) = (1, 1, 0) ∧ all3 (true, (), true) = (1, 0, 1) ∧ all3 (false, (), false) = (0, 0, 0) := by
  refine ⟨fun g ⟨k, _, v⟩ => ⟨trivial, fun _ e => ⟨(Option.some.inj e).symm, rfl⟩, fun u => ⟨v, ?_, rfl⟩⟩, ?_⟩
  · cases k <;> cases v <;> simp_all [pin]
  obtain ⟨plain, -⟩ := (pinned _ _ _ _ lax pin).1
  have fx (p : Prog Empty (fun _ => Unit) Prop) (h : NoDraw p) : Env.closed.Pr p = if val (fun _ => ()) p then 1 else 0 := by
    rw [Env.closed, Math.fixed_pr, fixed_eq_val _ h]; split_ifs with e <;> simp [e]
  refine ⟨plain, ?_⟩
  intro T all3
  have a (c : lax.Claim) : all3 c = (if (some c.2.2 ≠ val (fun _ => ()) (pin.star c.1 ())) then 1 else 0,
      if (c.1, c.2.2) = (false, true) then 1 else 0, if c.1 = true then 1 else 0) := by
    refine Prod.ext ((fx _ ?_).trans ?_) (Prod.ext ((fx _ ?_).trans ?_) ((fx _ ?_).trans ?_))
    · exact noDraw_bind (f := fun _ => pure _) (noDraw_bind (plain c.1 c.2.1) fun _ => noDraw_pure _) fun _ => noDraw_pure _
    · simp [Core.anyOf, T]
    · exact noDraw_bind (pin.pick_plain [c]) fun _ => trivial
    · obtain ⟨_ | _, _, _ | _⟩ := c <;> simp [Pin.liar, pin] <;> decide
    · exact noDraw_bind (f := fun _ => pure _) (noDraw_map _ (noDraw_all fun _ => trivial)) fun _ => noDraw_pure _
    · cases e : c.1 <;> simp [Core.anyOf, Pin.twice, pin, e]
  have s (k : Bool) : val (fun _ => ()) (pin.star k ()) = if k then none else some false := by
    cases k
    · have : ∃! s : Bool, s = false := ⟨false, rfl, fun _ => id⟩
      simp [Pin.star, pin, this]
    · have : ¬ ∃! _s : Bool, True := fun ⟨x, _, h⟩ => by cases (h true trivial).trans (h false trivial).symm
      simp [Pin.star, pin, this]
  simp [a, s]
end Vrf.Vole.QWitness
