import Bridge.Proof.Contained
import Games.N000001.Committee
import Games.Rational.Prog
/-! Machine part of note 000001: a committee running the programs behind an honest network is a signer; the game on the programs bounds
existential forgery against it. -/
open Sylvanite Common Common.Threshold Classical
namespace Games.N000001
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Threshold.Scheme τ O RO}

theorem bind_le_add {β} {p : PMF β} {f g h : β → PMF Bool} (e : ∀ b, f b true ≤ g b true + h b true) :
    (p.bind f) true ≤ (p.bind g) true + (p.bind h) true := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (e b) _

theorem adv_le_add (M : Model S) (E C) (win : Goal S α) (c : Config S → Prop) (A) :
    M.adv E C win A ≤ M.adv E C (fun a g => do pure ((← win a g) ∧ c g)) A + M.adv E C (fun _ g => pure (¬ c g)) A := by
  simp only [Model.adv, pr_eq]
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) (bind_le_add fun s => ?_)
  simp only [Model.game, bit, up_bind, bind_assoc, run_bind, PMF.map_bind]
  refine bind_le_add fun o => ?_
  by_cases h : c o.1.2
  · simp only [h, and_true, up_pure, Comp.run, PMF.pure_bind]; exact le_self_add
  · refine (PMF.coe_le_one ..).trans (le_add_left (le_of_eq ?_))
    simp [h, up_pure, Comp.run, PMF.pure_map]

open Bridge hiding up
open _root_.Threshold _root_.Threshold.Moulin
variable (code : Entry → Lang.Proc) (W : Moulin.Num → Com)

/-- The parties of the note's common game, on the program `code`. -/
noncomputable abbrev parties := Bridge.scheme (codeMachine code) (fun _ : Unit => codeMachine code) W Fips.verify
noncomputable abbrev rules : Model (parties code W) := model _ _ W _

/-- A standard forger wins against the committee at most as often as the note's reduction wins the game under `Secure`, plus the chance that a party answers a
command to sign that names another key than its batch holds. Counts of moves carry over. -/
theorem parties_le {N : Network (parties code W)} (hN : N.Honest) (hW : ∀ d, (W d).Fit) (s₀ A) (hA : Rational (N.plays s₀ A (first W))) :
    let B := (reduce (N.plays s₀ A)).mapQ (·.1)
    (Games.rom (fun _ => PMF.uniformOfFintype E2E.Y) ((N.scheme (rules code W) (corrupt W)).euf A) true).toReal ≤
      succ (codeMachine code) W Fips.verify B +
        (rules code W).adv Bridge.rom (corrupt W) (fun _ g => pure (∃ i, (g.state i).misnamed)) (N.plays s₀ A) ∧
    ∀ (cost : Cmd XQ → ℕ) o a b n qs, (∀ x c, Sends x c → cost c.1 ≤ (o x).toNat) → (∀ i, (N.start i).Calls o a) → (∀ m x, (N.sign m x).Calls o b) →
      (∀ k, (A k).Cost (Sum.elim (fun q => (o (.oracle q)).toNat) fun _ => 0) n) → (∀ k, (A k).Cost signs qs) → B.Budget cost (a + (n + b * qs)) := by
  refine ⟨?_, fun cost o a b n qs h ha hb hn hs => (onProgram code W _).2 cost o _ h (plays_calls s₀ A o ha hb hn hs _)⟩
  have one := forged_le (corrupt W) hN (M := rules code W) (bears (S := parties code W) _).1 Bridge.rom 1 s₀ A
    (fun w f => (rules code W).New w w.Approved false 1 f ∧ ∀ c r, w.Approved c r → r.share.key = f.origin.key → r.msg = f.msg → r.share = f.origin)
    fun w f no new => ⟨new _ _ fun _ _ => id, fun c r a _ e => (no c r e a).elim⟩
  have two := adv_le_add (rules code W) Bridge.rom (corrupt W) (atHome _ _ W _) (fun g => ∀ i, ¬ (g.state i).misnamed) (N.plays s₀ A)
  have three := (onProgram code W (N.plays s₀ A)).1 hW hA (atHome _ _ W _) (by simp)
  have same : (rules code W).forged 1 (fun w f => (rules code W).New w w.Approved false 1 f ∧
      ∀ c r, w.Approved c r → r.share.key = f.origin.key → r.msg = f.msg → r.share = f.origin) = atHome _ _ W _ := by
    funext f g
    apply up_bijective.1
    simp only [atHome, Model.unapproved, Model.forged, up_bind, up_pure, bind_assoc, Comp.bind, and_assoc]
  rw [same, Bridge.rom, law_random] at one
  simp only [not_forall, not_not] at two
  exact one.trans (two.trans (add_le_add three le_rfl))

/-- The premise on draws holds for a forger with dice behind a network whose draws are rational. -/
theorem plays_rational {N : Network (parties code W)} (h : Rational (N.start (first W))) (h' : ∀ m x, Rational (N.sign m x)) (s₀)
    (A : _ → Dice (XQ ⊕ Octets) (SumR (fun _ => E2E.Y) fun _ => Option Octets) (Octets × Option Octets)) :
    Rational (N.plays s₀ (fun k => dice (A k)) (first W)) := by
  have bind {α β} {p : Common.Prog (Move (parties code W)) Move.Reply α} {k : α → Common.Prog _ _ β} (h : Rational p) (hk : ∀ a, Rational (k a)) :
      Rational (p >>= k) := by
    induction p with
    | ret a => exact hk a
    | draw p c ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
    | ask x c ih => exact fun y => ih y (h y)
  refine bind h fun ⟨k, x⟩ => bind ?_ fun _ => trivial
  beta_reduce
  induction A ((first W).1, some k) generalizing x with
  | pure a => trivial
  | unif n c ih =>
    refine ⟨⟨Skel.Dist.unif (List.finRange (n + 1)), ?_⟩, fun i => ih i x⟩
    ext x
    cases x with
    | none =>
      have : (Skel.Dist.unif (List.finRange (n + 1))).mass = 1 := Skel.Dist.mass_unif (by simp)
      refine Eq.trans (by simp) (show 0 = Bridge.weight _ none by simp [Bridge.weight, this])
    | some i =>
      have := tsum_weight (Skel.Dist.unif (List.finRange (n + 1))) (f := fun x => if x = i then 1 else 0) fun _ => by positivity
      rw [tsum_eq_single i (by simp +contextual), Skel.Dist.E_unif, Games.Rational.lsum_eq, ← Fin.sum_univ_def] at this
      refine Eq.trans ?_ ((by simpa using this.symm : ENNReal.ofReal ((n : ℝ) + 1)⁻¹ = Bridge.weight _ (some i)))
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one]
      simp
  | query q c ih =>
    rcases q with q | m
    · exact fun y => ih y x
    · have : ∀ {α β} (p : Comp (Move (parties code W)) Move.Reply α) (f : α → Comp _ _ β), down (p.bind f) = down p >>= fun a => down (f a) :=
        fun p f => up_bijective.1 (by simp only [up_bind, up_down])
      simp only [dice, Comp.sim, Network.moves, this, down_up]
      exact bind (h' m x) fun o => ih _ _

end Games.N000001
