import Reproof.GameAttacks
/-! Variants that drop one hypothesis, each with an adversary that wins. -/
open Finset Classical
noncomputable section
namespace Reproofs.ReproofResults
open Reproofs Law
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret

theorem adv_once {X W Ans : Type} {R : X → W → Prop} (O : X → W → Law Ans) (q : Request R)
    (test : Ans → Bool) : ∃ Adv, adv (game Adv O 1 false) (game (R := R) Adv O 1 true)
      = |((O q.1.1 (q.1.2 false)).Pr fun a => test a) - (O q.1.1 (q.1.2 true)).Pr fun a => test a| :=
  ⟨script (fun _ => q) fun l => l.any test, by simp only [adv, game, play_once, w_map]⟩

/-- Plain salts (T = 0), from any law on any V.  The digest is an additive function β of the leaf,
the challenge removes the shift, and the proof shows the challenge alone. -/
theorem plain_salt_loses {A V Z : Type} [AddCommGroup A] [AddCommGroup V] [AddCommGroup Z] [Finite A]
    (β : A →+ Z) (a : A) (ha : β a ≠ 0) (ϖ : Law V) :
    let I := sealAll Z Unit (fun (_ : Unit) (_ : Bool) => True) fun b => if b then a else 0
    let K : Compiler Unit Unit Z Unit A V Z Z := ⟨fun _ _ => True, fun _ _ y => β y.1,
      fun _ _ k _ d _ => (d ()).getD 0 - β (k.headD 0),
      fun _ rc => rc.2.2.2.map fun o => o.1.2.headD 0, ret 0, unif A, ϖ, 1⟩
    ∃ Adv, adv (game Adv (prove I K) 1 false) (game (R := I.R) Adv (prove I K) 1 true) = 1 := by
  intro I K
  obtain ⟨Adv, h⟩ := adv_once (R := I.R) (prove I K) ⟨((), id), fun _ => trivial⟩ (· = some 0)
  refine ⟨Adv, h.trans ?_⟩
  simp [Pr, I, K, prove, proveAll, retry, attemptT, attemptS, sealAll, exec, record, Compiler.result,
    digests, ha]

/-- No shift, with a universal key and leaves 0 or 1: the digest is a bit β of u' / s. -/
theorem no_shift_loses {F : Type} [Field F] [Finite F] (β : F →+ ZMod 2) (hβ : Function.Surjective β) :
    let I := sealAll Unit Unit (fun (_ : Unit) (_ : Bool) => True) fun b => if b then (1 : F) else 0
    let K : Compiler Unit Unit Unit Unit F F (ZMod 2) (ZMod 2) := ⟨fun _ _ => True,
      fun _ _ y => β (y.1 / y.2), fun _ _ _ _ _ _ => (),
      fun _ rc => some ((rc.2.2.1 ()).getD 0 - β (rc.1 1)),
      (unif F).map AddMonoidHom.mulLeft, ret 0, unif F, 1⟩
    Universal K.key ∧ ∃ Adv, 1 / 2 - (Nat.card F : ℝ)⁻¹
      ≤ adv (game Adv (prove I K) 1 false) (game (R := I.R) Adv (prove I K) 1 true) := by
  intro I K
  obtain ⟨Adv, h⟩ := adv_once (R := I.R) (prove I K) ⟨((), id), fun _ => trivial⟩ (· = some 0)
  refine ⟨fun s hs => ext_E fun f => ?_, Adv, h ▸ le_trans ?_ (le_abs_self _)⟩
  · simp only [K, E_map]; exact E_unif_inj (mul_left_injective₀ hs) f
  have e : ∀ b, ((prove I K () b).Pr fun a => decide (a = some 0)) = (unif F).E fun θ => (unif F).E
      fun s => ind (β (((if b then 1 else 0) + θ * s) / s) - β θ = 0) := fun b => by
    simp [Pr, I, K, prove, proveAll, retry, attemptT, attemptS, sealAll, exec, record,
      Compiler.result, digests, ind]
    refine E_congr _ fun θ => ?_
    erw [pi_ret fun _ : Fin 1 => (0 : F), E_ret, add_zero]
    exact (E_pi_coord (fun _ : Unit => unif F) () fun s =>
      if β (((if b then 1 else 0) + θ * s) / s) - β θ = 0 then 1 else 0).trans
      (E_congr _ fun _ => by congr)
  have a : 1 - (Nat.card F : ℝ)⁻¹ ≤ (prove I K () false).Pr fun a => decide (a = some 0) := by
    rw [e, ← w_unif (0 : F), w_eq, ← (unif F).E_const 1, ← E_sub, ← (unif F).E_const ((unif F).E _)]
    refine E_mono _ fun θ => E_mono _ fun s => ?_
    by_cases c : s = 0
    · simp [c, ind_nonneg]
    · simp [c, ind]
  have b : ((prove I K () true).Pr fun a => decide (a = some 0)) ≤ 1 / 2 := by
    have : ((unif F).E fun s => ind (β s⁻¹ = 0)) = 1 / 2 := by
      rw [E_unif_inj inv_injective fun s => ind (β s = 0), ← Pr_ind, ← w_map,
        map_unif_surj β β.map_add hβ]; simp
    rw [e, ← this]
    refine E_le _ fun θ => E_mono _ fun s => ind_mono fun h => ?_
    by_cases c : s = 0
    · simp [c]
    · simpa [add_div, c] using h
  exact le_trans (by linarith) (sub_le_sub a b)

/-- the prover of Section 2 that sends its witness if the first challenge equals its first message -/
def echoed (Y A : Type) [Finite Y] [Nonempty Y] : IOP Unit Bool Y (Y ⊕ Bool) Y Empty A :=
  ⟨fun _ _ => True, 2, Empty.elim, fun _ _ => unif Y,
    fun _ w r c => c.head?.elim (.inl r) fun c₁ => .inr (if c₁ = r then w else false),
    fun _ _ _ _ => Empty.elim, fun _ _ _ _ => False, fun _ _ _ => Empty.elim,
    fun _ _ _ _ _ _ _ h => h.elim⟩

/-- (PWI) up to a small error is not enough.  At fixed challenges the messages for the two witnesses differ with probability 1/|Y|, and the hash that echoes the first message shows the witness.  With the views c₁ = m₁ called bad, (PWI) holds, and under that hash every attempt aborts. -/
theorem echo_loses {Y A V : Type} [Finite Y] [Inhabited Y] [AddCommGroup A] [AddCommGroup V]
    (τ : Law (V →+ A)) (κ : Law A) (ϖ : Law V) :
    let I := echoed Y A
    let K := fun Good => (⟨Good, fun _ => Empty.elim,
      fun _ _ _ m _ _ => (m.headD (.inr false)).elim id fun _ => default,
      fun _ rc => rc.2.2.2.bind fun o => o.1.1.head?, τ, κ, ϖ, 1⟩ :
      Compiler Unit (Y ⊕ Bool) Y Empty A V Unit (Y ⊕ Bool))
    let Good := fun (_ : Unit) (v : View (Y ⊕ Bool) Y) => v.1.getLast? ≠ v.2.getLast?.map .inl
    (∀ c₂ c₁, ((unif Y).Pr fun r => fed (I.msg () false r) [c₂, c₁] ≠ fed (I.msg () true r) [c₂, c₁])
      = (Nat.card Y : ℝ)⁻¹) ∧
    (∃ Adv, adv (game Adv (prove I (K fun _ _ => True)) 1 false)
      (game (R := I.R) Adv (prove I (K fun _ _ => True)) 1 true) = 1) ∧
    I.PWI Good ∧ ∀ w, prove I (K Good) () w = ret none := by
  intro I K Good
  obtain ⟨Adv, h⟩ := adv_once (R := I.R) (prove I (K fun _ _ => True)) ⟨((), id), fun _ => trivial⟩
    (· = some (.inr true))
  refine ⟨fun c₂ c₁ => ?_, ⟨Adv, h.trans ?_⟩, ?_, fun w => ext_E fun f => ?_⟩
  · rw [← w_unif c₁, w_eq]
    exact E_congr _ fun r => by simp [I, echoed, fed, eq_comm]
  · simp [Pr, I, K, prove, proveAll, retry, attemptT, attemptS, echoed, exec, record, Compiler.result]
  · rintro _ w w' ⟨m, c⟩ - - hc g
    obtain ⟨c₂, c₁, rfl⟩ := List.length_eq_two.mp hc
    refine E_congr _ fun r => ?_
    by_cases e : c₁ = r
    · have : ∀ y, [y, Sum.inl r] ≠ m := by rintro y rfl; exact g (by simp [e])
      simp [I, echoed, fed, this]
    · simp [I, echoed, fed, e]
  · simp [I, K, Good, prove, proveAll, retry, attemptT, attemptS, echoed, exec, record,
      Compiler.result]

section reproof
variable {F P V' Z' W Ω Msg C J A V Z : Type} [Field F] [Finite F] [AddCommGroup V'] [Finite V']
  [AddCommGroup A] [AddCommGroup V] [Fintype J]

/-- With a final test that only Check can fail, Derive gives an object at its first attempt, and
that object is a valid child for the same statement. -/
theorem oneSlot_complete (h' : (Fin 1 → F) × V' → Z') (G τ) (π : P)
    (I : IOP (F × (Fin 1 → F) × F) W Ω Msg C J A) (K : Compiler _ Msg C J A V Z P) (wires)
    (hG : ∀ x v, K.Good x v) (hO : ∀ x rc, K.Out x rc = some π) (hc : K.cap = 1) (x u o) :
    let c := oneSlot P h' G τ
    (c.derive I K wires x u).w o ≠ 0 → o.1 = some π ∧ c.Valid x (fun _ => (true, x, π, o.2), 0) := by
  intro c h
  have e : ∀ ρ w, prove I (c.checked K) (x, ρ, mle c.μ ρ) w = ret (some π) := fun ρ w =>
    ext_E fun f => by
      simp [prove, proveAll, retry, attemptT, attemptS, record, Compiler.result, Circuit.checked, hG,
        hO, hc, c, oneSlot_check, oneSlot_mle, Option.filter]
  simp only [Circuit.derive, bind_eq, pure_eq, e, ret_bind] at h
  obtain ⟨a, -, h⟩ := supp_bind h
  rw [← supp_ret h]
  exact ⟨rfl, fun _ => (oneSlot_check _ _ _ _).mpr fun _ => oneSlot_mle _ _ _ _, Or.inr rfl⟩

/-- A pad under a plain salt (T' = 0): h' shows the pad, the challenge cancels it, and the point ρ
tells a re-proof from a fresh proof, whatever the IOP. -/
theorem plain_pad_loses (π : P) (I : IOP (F × (Fin 1 → F) × F) W Ω Msg C J A)
    (K : Compiler _ Msg C J A V Z P) (wires) :
    let c := oneSlot P (V' := V') Prod.fst
      (fun _ ch _ _ d _ => (if (ch ()).1.1 then 1 else 0) - d 0) (ret 0)
    ∃ Adv, adv (game Adv (c.derive I K wires) 1 false)
      (game (R := c.Valid) Adv (c.derive I K wires) 1 true) = 1 := by
  intro c
  obtain ⟨Adv, h⟩ := adv_once (R := c.Valid) (c.derive I K wires)
    ⟨(1, fun b => (fun _ => (b, 1, π, 0, 0), (1, 1))),
      fun _ => ⟨fun _ => (oneSlot_check _ _ _ _).mpr fun _ => rfl, Or.inl (mul_one 1)⟩⟩
    fun o => o.2.1 0 = 1
  refine ⟨Adv, h.trans ?_⟩
  simp [Pr, c, Circuit.derive, Circuit.accLaw, Circuit.acc, accP, oneSlot]

/-- Admission that does not test the claims.  The IOP sends one bit, whether its witness is valid,
so it has (PWI).  A child with a false claim makes that bit false, except with probability 1/|F|. -/
theorem lenient_check_loses (h' : (Fin 1 → F) × V' → Z') (τ) (key : Law (V →+ A)) (κ ϖ) :
    let c := oneSlot Bool h' (fun _ _ _ _ _ _ => 0) τ
    let I : IOP _ _ Unit Bool Unit Empty A := ⟨c.Holds, 1, Empty.elim, fun _ _ => ret (),
      fun st a _ _ => c.Holds st a, fun _ _ _ _ => Empty.elim, fun _ _ _ _ => False,
      fun _ _ _ => Empty.elim, fun _ _ _ _ _ _ _ h => h.elim⟩
    let K : Compiler _ Bool Unit Empty A V Unit Bool := ⟨fun _ _ => True, fun _ => Empty.elim,
      fun _ _ _ _ _ _ => (), fun _ rc => rc.2.2.2.bind fun o => o.1.1.head?, key, κ, ϖ, 1⟩
    let Lenient := fun x (u : (Unit → Trip F F Bool 1) × F × F) =>
      (∀ l, c.rows (u.1 l) (c.child (u.1 l))) ∧ c.Φ x (fun l => ((u.1 l).1, (u.1 l).2.1)) u.2
    I.PWI K.Good ∧ ∃ Adv, adv (game Adv (c.derive I K fun _ a => a) 1 false)
      (game (R := Lenient) Adv (c.derive I K fun _ a => a) 1 true) = 1 - (Nat.card F : ℝ)⁻¹ := by
  intro c I K Lenient
  obtain ⟨Adv, h⟩ := adv_once (R := Lenient) (c.derive I K fun _ a => a)
    ⟨(1, fun b => (fun _ => (true, 1, true, 0, if b then 1 else 0), 0)),
      fun _ => ⟨fun _ => rfl, Or.inr rfl⟩⟩ fun o => o.1 = some true
  refine ⟨fun _ _ _ ⟨_, v⟩ a b hv _ => ?_, Adv, h.trans ?_⟩
  · obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp hv
    simp only [IOP.p, I, fed, show c.Holds _ _ ↔ True from iff_true_intro a,
      show c.Holds _ _ ↔ True from iff_true_intro b]
  have e : ∀ ρ a, prove I (c.checked K) (1, ρ, mle c.μ ρ) a
      = ret (some (decide (c.Holds (1, ρ, mle c.μ ρ) a))) := fun ρ w =>
    ext_E fun f => by
      simp [prove, proveAll, retry, attemptT, attemptS, record, Compiler.result, Circuit.checked, I, K,
        exec, c, oneSlot_check, oneSlot_mle, Option.filter]
  have g : ∀ (y : F) η k s T, let o := c.acc 1 (fun _ => (true, 1, true, 0, y), 0) η k s T
      c.Holds (1, o.1, mle c.μ o.1) o.2 ↔ y * η 0 = 0 := fun y η k s T => by
    simp only [c, oneSlot_mle]
    simp [Circuit.Holds, Circuit.acc, accP, accV, oneSlot, Circuit.U, Circuit.Γ₀, Circuit.cl, gpoly,
      fix, cube, mle, sum_cube_one, Fin.consEquiv]
    rw [← mul_eq_zero]
    constructor <;> intro h <;> linear_combination -h
  have u : ((unif (Fin 1 → F)).E fun η => ind (η 0 = 0)) = (Nat.card F : ℝ)⁻¹ := by
    rw [← pi_unif (A := fun _ : Fin 1 => F), E_pi_coord _ 0 fun t => ind (t = 0), ← w_unif (0 : F), w_eq]
    exact E_congr _ fun _ => by unfold ind; congr
  have u1 : (Nat.card F : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.card_pos)
  simp only [Pr_ind, Circuit.derive, Circuit.accLaw, bind_eq, pure_eq, e, E_bind, E_ret, g]
  simp [ind] at u ⊢
  rw [u, abs_of_nonneg (by linarith)]
end reproof

section tapes
variable {T₀ T₁ : Type} [AddCommGroup T₀] [AddCommGroup T₁] [Finite T₀] [Finite T₁]

/-- One tape for all attempts and a different witness for each b: the rule asks only that each
attempt number is used at most Q times, so Q R attempts meet it, and requests may repeat. -/
theorem tape_rule_met {T : Type} (τ : T) (Q R : ℕ) :
    let pr := fun (b : Bool) (q : Fin Q × Fin R) => ((b, q), τ)
    (∀ l, TapeRule pr (fun i => i.2.2) Q l ↔ ∀ i, (l.filter fun q => q.2 = i).length ≤ Q) ∧
    ∃ l, l.length = Q * R ∧ TapeRule pr (fun i => i.2.2) Q l := by
  intro pr
  have a : ∀ l, TapeRule pr (fun i => i.2.2) Q l ↔ ∀ i, (l.filter fun q => q.2 = i).length ≤ Q :=
    fun l => ⟨fun h i => by simpa using h.2 true i,
      fun h => ⟨fun _ _ _ _ => by simp [pr], fun _ i => by simpa using h i⟩⟩
  refine ⟨a, univ.toList, by simp, (a _).mpr fun i => ?_⟩
  rw [← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
  refine (card_le_card_of_injOn (t := univ) Prod.fst (by simp) ?_).trans (by simp)
  intro p hp q hq e
  simp only [List.toFinset_filter, coe_filter, Set.mem_setOf_eq, decide_eq_true_eq] at hp hq
  exact Prod.ext e (hp.2.trans hq.2.symm)

omit [AddCommGroup T₀] [AddCommGroup T₁] [Finite T₀] [Finite T₁] in
/-- asking a rule on every history loses nothing: stop where it would fail -/
theorem example_tape {Req Ans : Type} (Rule : List Req → Prop) (A : Adversary Req Ans) :
    ∃ A' : Adversary Req Ans, A'.guess = A.guess ∧
      (∀ hist q, (A'.ask hist).w (some q) ≠ 0 → Rule (q :: hist.map Prod.fst)) ∧ ∀ hist,
      (∀ q, (A.ask hist).w (some q) ≠ 0 → Rule (q :: hist.map Prod.fst)) → A'.ask hist = A.ask hist := by
  refine ⟨⟨fun hist => if ∀ q, (A.ask hist).w (some q) ≠ 0 → Rule (q :: hist.map Prod.fst)
    then A.ask hist else ret none, A.guess⟩, rfl, fun hist q h => ?_, fun hist h => ite_eq_left h⟩
  dsimp only at h
  split_ifs at h with c
  · exact c q h
  · exact absurd (supp_ret h) (by simp)

/-- Without the rule, two requests that are equal only for b = 0 win, even against random functions. -/
theorem tape_rule_needed (τ : T₀ × T₁) :
    let g := saltedGame (script (fun n => decide (n = 1)) fun l => l.head? = l.getLast?)
      (fun b q => (b && q, τ)) (fun _ t => t) 2
    adv ((unif _).bind (g false)) ((unif _).bind (g true)) = 1 - (Nat.card T₁ : ℝ)⁻¹ := by
  intro g
  have u1 : (Nat.card T₁ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.card_pos)
  have a : ((unif _).bind (g false)).w true = 1 := by
    rw [w_eq]; simp [g, saltedGame, Adversary.play, script]
  have b : ((unif _).bind (g true)).w true = (Nat.card T₁ : ℝ)⁻¹ := by
    rw [w_eq, E_bind, E_unif_prod]
    refine (E_congr _ fun F₁ => ?_).trans (E_const _ _)
    rw [E_update (false, τ.1 + F₁ (false, τ.2)), E_comm]
    refine (E_congr _ fun F₂ => ?_).trans (E_const _ _)
    rw [← w_unif (F₂ (true, τ.1 + F₁ (true, τ.2))), w_eq]
    refine E_congr _ fun z => ?_
    simp [g, saltedGame, Adversary.play, script, saltDraw]
  rw [adv, a, b, abs_of_nonneg (by linarith)]
end tapes
end Reproofs.ReproofResults
