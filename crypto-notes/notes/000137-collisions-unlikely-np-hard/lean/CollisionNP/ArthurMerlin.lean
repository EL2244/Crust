import CollisionNP.Proofs
import Shared.Complexity.Classes.Randomized
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Sampling

/-!
# One random string for all proofs (Section 7)

An Arthur-Merlin protocol can be repeated until one random string is right for all claims of a given length. After Arthur
has sent that string, these claims have ordinary proofs, and it does not matter that Merlin influences which of them come up.

A `Setup` describes the situation in which Arthur has sent some such strings and they are accurate. The chance that they are
not is paid for once, in `AMProvable.setup`, and is never mentioned again.
-/

noncomputable section

namespace CollisionNP

open Complexity
open Cryptography (PSample)

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {p yes no yes' no' : α → Prop} {β : α → Type} [∀ a, Coded (β a)]

/-- Arthur sends coins and Merlin replies. He can probably convince Arthur when `yes a` holds, and probably cannot when
`no a` holds. -/
def AMProvable (e : α → Tree) (yes no : α → Prop) : Prop :=
  ∃ (q : α → List Bool → Prop) (m : α → ℕ), Provable (ext e fun _ => List Bool) (fun x => q x.1 x.2) ∧ PTime e m ∧
    (∀ a, yes a → 2 / 3 ≤ coinProb (m a) (q a)) ∧ ∀ a, no a → coinProb (m a) (q a) ≤ 1 / 3

/-- A coin as a bit. -/
def bitEquiv : Bool ≃ F2 := ⟨F2.ofBool, F2.toBool, F2.toBool_ofBool, F2.ofBool_toBool⟩

/-- A uniform string of `m` coins. -/
def coins (m : ℕ) : Law (List Bool) := law fun r : Fin m → Bool => List.ofFn r

theorem pr_coins (m : ℕ) (F : List Bool → Prop) : (coins m).pr F = coinProb m F := (coinProb_eq_pr m F).symm

@[ptime] theorem pSample_coins {m : α → ℕ} (hm : PTime e m) : PSample e fun a => coins (m a) := by
  refine PSample.congr (ν := fun a => law fun r : Str (m a) => List.ofFn fun i => decide (r i = 1)) (by ptime) fun a => ?_
  exact (law_equiv (Equiv.piCongrRight fun _ : Fin (m a) => bitEquiv.symm) List.ofFn).symm

namespace AMProvable

theorem mono (h : AMProvable e yes no) (complete : ∀ a, yes' a → yes a) (sound : ∀ a, no' a → no a) :
    AMProvable e yes' no' :=
  let ⟨q, m, hq, hm, y, n⟩ := h
  ⟨q, m, hq, hm, fun a h => y a (complete a h), fun a h => n a (sound a h)⟩

theorem pull (h : AMProvable e yes no) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    AMProvable e' (fun a => yes (φ a)) fun a => no (φ a) :=
  let ⟨q, m, hq, hm, y, n⟩ := h
  ⟨fun a => q (φ a), fun a => m (φ a), hq.pull _ (hφ.ext_map fun _ => List Bool), hm.pull φ hφ, fun _ => y _, fun _ => n _⟩

theorem _root_.CollisionNP.Provable.amProvable (h : Provable e p) : AMProvable e p fun a => ¬p a :=
  ⟨fun a _ => p a, fun _ => 0, h.pull _ ptree_ext, .const 0, fun a h => by rw [coinProb_eq_one fun _ => h]; norm_num,
    fun a h => by rw [coinProb_eq_zero fun _ => h]; norm_num⟩

/-- Arthur may choose between two protocols. -/
protected theorem by_cases {c yes no : α → Prop} (hc : PDec e c)
    (h : AMProvable e (fun a => c a ∧ yes a) fun a => c a ∧ no a)
    (h' : AMProvable e (fun a => ¬c a ∧ yes a) fun a => ¬c a ∧ no a) : AMProvable e yes no := by
  classical
  obtain ⟨q, m, hq, hm, complete, sound⟩ := h
  obtain ⟨q', m', hq', hm', complete', sound'⟩ := h'
  refine ⟨fun a r => c a ∧ q a r ∨ ¬c a ∧ q' a r, fun a => if c a then m a else m' a, Robust.cases hc.weaken hq hq',
    .ite hc hm hm', fun a h => ?_, fun a h => ?_⟩ <;> by_cases k : c a
  · simpa [k] using complete a ⟨k, h⟩
  · simpa [k] using complete' a ⟨k, h⟩
  · simpa [k] using sound a ⟨k, h⟩
  · simpa [k] using sound' a ⟨k, h⟩

/-- Arthur may send anything that he can sample, and a gap from `j / d` to `(j + 1) / d` is enough. -/
theorem of_gap {μ : ∀ a, Law (β a)} {q : ∀ a, β a → Prop} {j d : α → ℕ} (hμ : PSample e μ)
    (hq : Provable (ext e β) fun x => q x.1 x.2) (hj : PTime e j) (hd : PTime e d) (pos : ∀ a, 0 < d a)
    (complete : ∀ a, yes a → (j a + 1) / d a ≤ (μ a).pr (q a)) (sound : ∀ a, no a → (μ a).pr (q a) ≤ j a / d a) :
    AMProvable e yes no := by
  obtain ⟨m, g, hm, hg, eq⟩ := hμ
  let q₁ (a : α) (r : List Bool) : Prop := q a (g a fun i => if r.getD i false then 1 else 0)
  have same (a : α) : coinProb (m a) (q₁ a) = (μ a).pr (q a) := by
    rw [eq, pr_law, ← pr_unif_equiv (Equiv.piCongrRight fun _ : Fin (m a) => bitEquiv)]
    exact coinProb_select Fin.val Fin.val_injective (fun i => i.2) fun r => q a (g a fun i => bitEquiv (r i))
  have hq₁ : Provable (ext e fun _ => List Bool) fun x => q₁ x.1 x.2 := by unfold q₁; polytime
  obtain ⟨q₂, hq₂, error⟩ := PIn.amplify hq₁ hm hd hj (.const 2) pos
  exact ⟨q₂, fun a => 2 * d a ^ 2 * 2 * m a, hq₂, by ptime,
    fun a h => le_trans (by norm_num) ((error a _ le_rfl).1 ((complete a h).trans (same a).ge)),
    fun a h => ((error a _ le_rfl).2 ((same a).le.trans (sound a h))).trans (by norm_num)⟩

/-- The error falls exponentially in the number of coins. -/
theorem amplify (h : AMProvable e yes no) : ∃ m : α → ℕ, PTime e m ∧ ∀ t : α → ℕ, PTime e t →
    ∃ q : α → List Bool → Prop, Provable (ext e fun _ => List Bool) (fun x => q x.1 x.2) ∧ ∀ a N, t a * m a ≤ N →
      (yes a → coinProb N (¬q a ·) ≤ 1 / 2 ^ t a) ∧ (no a → coinProb N (q a) ≤ 1 / 2 ^ t a) := by
  obtain ⟨q, m, hq, hm, complete, sound⟩ := h
  refine ⟨fun a => 18 * m a, by ptime, fun t ht => ?_⟩
  obtain ⟨q', hq', error⟩ := PIn.amplify hq hm (.const 3) (.const 1) ht fun _ => by decide
  refine ⟨q', hq', fun a N le => ?_⟩
  obtain ⟨y, n⟩ := error a N (le_trans (by ring_nf; rfl) le)
  refine ⟨fun h => ?_, fun h => n ((sound a h).trans (by norm_num))⟩
  rw [coinProb_not]
  linarith [y (le_trans (by norm_num) (complete a h))]

end AMProvable

/-! ## This is the class AM -/

theorem amProvable_of_inAM [Coded α] {L : PromiseProblem α} (h : L.InAM) : AMProvable enc (· ∈ L.yes) (· ∈ L.no) :=
  let ⟨q, c, hq, gap⟩ := PromiseProblem.inAM_iff.1 h
  ⟨q, fun a => poly c (codeLength a), hq, by ptime, gap⟩

theorem AMProvable.inAM [Coded α] {L : PromiseProblem α} (h : AMProvable enc (· ∈ L.yes) (· ∈ L.no)) : L.InAM :=
  let ⟨q, _, hq, hm, complete, sound⟩ := h
  PromiseProblem.inAM_iff.2 <| .of_gap q hq hm (.const 3) (.const 1) (fun _ => three_pos)
    (fun a h => le_trans (by norm_num) (complete a h)) fun a h => (sound a h).trans (by norm_num)

/-! ## Setups -/

/-- Arthur has sent some random strings, and they are accurate. A state consists of the input and these strings. -/
structure Setup (e : α → Tree) : Type 1 where
  State : Type
  code : State → Tree
  input : State → α
  reads : PTree code fun s => e (input s)
  /-- A protocol that works after the setup gives one that works from the start. -/
  descends : ∀ {yes no : α → Prop}, AMProvable code (fun s => yes (input s)) (fun s => no (input s)) → AMProvable e yes no

/-- Forgets the random strings, and keeps the input and one more variable. -/
abbrev Setup.forget (W : Setup e) (x : Σ s, β (W.input s)) : Σ a, β a := ⟨W.input x.1, x.2⟩

theorem Setup.reads_forget (W : Setup e) (β : α → Type) [∀ a, Coded (β a)] :
    PTree (ext W.code fun s => β (W.input s)) fun x => ext e β (W.forget x) := W.reads.ext_map β

/-- One setup after another. -/
abbrev Setup.trans (W : Setup e) (W' : Setup W.code) : Setup e where
  State := W'.State
  code := W'.code
  input s := W.input (W'.input s)
  reads := W.reads.pull _ W'.reads
  descends h := W.descends (W'.descends h)

/-- Arthur sends `m a` coins, which are probably accurate. The protocol that follows is run, with a clock, even if they are
not. -/
def Setup.ofCoins {m : α → ℕ} (hm : PTime e m) (accurate : α → List Bool → Prop)
    (likely : ∀ a, coinProb (m a) (¬accurate a ·) ≤ 1 / 8) : Setup e where
  State := {x : Σ _ : α, List Bool // accurate x.1 x.2}
  code := sub (ext e fun _ => List Bool) _
  input s := s.1.1
  reads := PTree.self.fst
  descends {yes no} h := by
    obtain ⟨m', hm', amplify⟩ := h.amplify
    obtain ⟨q, hq, error⟩ := amplify _ (.const 3)
    obtain ⟨V, hV, spec⟩ := PIn.exists_lang hq
    obtain ⟨c, enough⟩ := ((PBound.const 3).mul hm'.pbound).le_poly_size
    have base : PTime e e := PTree.self
    let message (a : α) : Law (List Bool) := (coins (m a)).bind fun r =>
      (coins (poly c (codeLength (e a, r)))).map fun r' => encode ((e a, r), r')
    have rare (a : α) (F : List Bool → Prop) (h : ∀ r, accurate a r →
        coinProb (poly c (codeLength (e a, r))) (fun r' => F (encode ((e a, r), r'))) ≤ 1 / 2 ^ 3) :
        (message a).pr F ≤ 1 / 4 := by
      refine ((coins (m a)).ex_le_add_pr (bad := (¬accurate a ·)) (c := 1 / 2 ^ 3) (by norm_num)
        (fun _ => Law.pr_le_one _ _) fun r hr => (pr_coins _ _).trans_le (h r (not_not.1 hr))).trans ?_
      rw [pr_coins]
      linarith [likely a]
    refine .of_gap (μ := message) (q := fun _ w => w ∈ V) (by unfold message; ptime) (PIn.of_mem hV .var) (.const 1)
      (.const 4) (fun _ => by decide) (fun a h => ?_) fun a h => ?_
    · have := rare a (· ∉ V) fun r hr => le_trans (coinProb_mono fun r' _ => mt (spec ⟨⟨⟨a, r⟩, hr⟩, r'⟩).1)
        ((error ⟨⟨a, r⟩, hr⟩ _ (enough ⟨⟨a, r⟩, hr⟩)).1 h)
      rw [Law.pr_not] at this
      push_cast
      linarith
    · exact (rare a (· ∈ V) fun r hr => le_trans (coinProb_mono fun r' _ => (spec ⟨⟨⟨a, r⟩, hr⟩, r'⟩).2)
        ((error ⟨⟨a, r⟩, hr⟩ _ (enough ⟨⟨a, r⟩, hr⟩)).2 h)).trans (by norm_num)

namespace AMProvable

variable {yes no : ∀ a, β a → Prop}

/-- **One string for all claims.** After a setup, every true short claim has an ordinary proof, and no false one has. -/
theorem setup (h : AMProvable (ext e β) (fun x => yes x.1 x.2) fun x => no x.1 x.2) (short : Bounded e β) :
    ∃ (W : Setup e) (q : ∀ s, β (W.input s) → Prop),
      Provable (ext W.code fun s => β (W.input s)) (fun x => q x.1 x.2) ∧
      (∀ s b, yes (W.input s) b → q s b) ∧ ∀ s b, q s b → ¬no (W.input s) b := by
  obtain ⟨m, hm, amplify⟩ := h.amplify
  obtain ⟨M, hM, le⟩ := exists_uniform_bound hm.pbound short
  obtain ⟨ℓ, hℓ, fits⟩ := exists_padding short
  obtain ⟨q, hq, error⟩ := amplify (fun x => ℓ x.1 + 5) (by ptime)
  let N (a : α) := (ℓ a + 5) * M a
  let errs (a : α) (b : β a) (r : List Bool) : Prop := yes a b ∧ ¬q ⟨a, b⟩ r ∨ no a b ∧ q ⟨a, b⟩ r
  have each (a : α) (b : β a) : coinProb (N a) (errs a b) ≤ 1 / 2 ^ (ℓ a + 5) + 1 / 2 ^ (ℓ a + 5) := by
    obtain ⟨y, n⟩ := error ⟨a, b⟩ (N a) (Nat.mul_le_mul_left _ (le _))
    have guarded {c : Prop} {F : List Bool → Prop} (h : c → coinProb (N a) F ≤ 1 / 2 ^ (ℓ a + 5)) :
        coinProb (N a) (fun r => c ∧ F r) ≤ 1 / 2 ^ (ℓ a + 5) := by
      by_cases hc : c
      · exact (coinProb_mono fun _ _ => And.right).trans (h hc)
      · exact (coinProb_eq_zero fun _ h => hc h.1).trans_le (by positivity)
    exact coinProb_or_le.trans (add_le_add (guarded y) (guarded n))
  have likely (a : α) : coinProb (N a) (fun r => ¬∀ b, ¬errs a b r) ≤ 1 / 8 := calc
    _ ≤ coinProb (N a) fun r => ∃ w : List Bool, w.length ≤ ℓ a ∧ ∃ b, encode b = w ∧ errs a b r :=
      coinProb_mono fun r _ h =>
        let ⟨b, hb⟩ := not_forall.1 h
        ⟨_, fits a b, b, rfl, not_not.1 hb⟩
    _ ≤ 2 ^ (ℓ a + 1) * (1 / 2 ^ (ℓ a + 5) + 1 / 2 ^ (ℓ a + 5)) := coinProb_exists_le _ fun w _ => by
      by_cases code : ∃ b : β a, encode b = w
      · obtain ⟨b, rfl⟩ := code
        exact (coinProb_mono fun r _ ⟨b', eq, h⟩ => encode_injective eq ▸ h).trans (each a b)
      · exact (coinProb_eq_zero fun r ⟨b, h, _⟩ => code ⟨b, h⟩).trans_le (by positivity)
    _ = 1 / 8 := by field_simp; ring
  refine ⟨.ofCoins (m := N) (by unfold N; ptime) (fun a r => ∀ b, ¬errs a b r) likely, fun s b => q ⟨s.1.1, b⟩ s.1.2, ?_,
    fun s b h => not_not.1 fun k => s.2 b (.inl ⟨h, k⟩), fun s b h k => s.2 b (.inr ⟨k, h⟩)⟩
  exact hq.pull (fun x : Σ s : {x : Σ _ : α, List Bool // ∀ b, ¬errs x.1 b x.2}, β s.1.1 => ⟨⟨x.1.1.1, x.2⟩, x.1.1.2⟩)
    ((PTree.self.fst.fst.node PTree.self.snd).node PTree.self.fst.snd)

/-- Merlin may speak first. -/
protected theorem ex (h : AMProvable (ext e β) (fun x => yes x.1 x.2) fun x => no x.1 x.2) (short : Bounded e β)
    (hβ : Recognized e β) : AMProvable e (fun a => ∃ b, yes a b) fun a => ∀ b, no a b :=
  let ⟨W, _, hq, complete, sound⟩ := h.setup short
  W.descends <| (Provable.ex (short.pull _ W.reads) (hβ.pull _ W.reads) hq).amProvable.mono
    (fun s => .imp (complete s)) fun s h ⟨b, hb⟩ => sound s b hb (h b)

/-- Merlin may add an ordinary proof to his reply. -/
protected theorem and {yes no : α → Prop} (h : AMProvable e yes no) (hp : Provable e p) :
    AMProvable e (fun a => p a ∧ yes a) fun a => p a → no a := by
  obtain ⟨q, m, hq, hm, complete, sound⟩ := h
  refine ⟨fun a r => p a ∧ q a r, m, (hp.pull _ ptree_ext).and hq, hm,
    fun a h => (complete a h.2).trans (coinProb_mono fun _ _ k => ⟨h.1, k⟩), fun a h => ?_⟩
  by_cases hp : p a
  · exact (coinProb_mono fun _ _ => And.right).trans (sound a (h hp))
  · exact (coinProb_eq_zero fun _ k => hp k.1).trans_le (by norm_num)

end AMProvable

end CollisionNP
