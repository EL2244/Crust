import Vrf.Transparency.Proof.Bytes.Calls
import Vrf.Vole.Sound.Proof.Spec
/-! # Runs of the verifier and the simulator, read in a table -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Shape Vrf.Vole.Sound Rounds Function
variable {cap : ℕ} {T T' : Tb cap} {κ : Kit cap}

section Any
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} {s : R.St} {T : Table V} {g : (z : Z) → V z}
  {σ : O.Salt} {f : S.First} {q : S.Tags} {π : O.C.Later} {a b : ℕ}
/-- The steps from the first message to the last digest. -/
def Links' (O : Ops R Z V) (T : Table V) (s : R.St) (h : O.C.D) : Prop := ∃ σ f m h₁ α β m₁ h₂ a l out b b0,
  Can T (O.C.first s σ f m) h₁ ∧ Can T (O.C.second h₁ α β m₁) h₂ ∧ Can T (O.C.rounds R.more a h₂ l) out ∧ Can T (O.C.third out.1 b b0) h
theorem replay_links {h} (c : Can T (O.C.replay s σ f q π) h) : Links' O T s h := by
  simp only [Chain.replay, can_bind] at c
  obtain ⟨h₁, a₁, ⟨M, c₁⟩, -, h₂, a₃, out, a₄, χ, -, a₆⟩ := c
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, a₁, a₃, a₄, a₆⟩
theorem fake_links {F : Faker O} {say m} (h : Can T (O.fake F (s, say)) (some m)) : Links' O T s m.h := by
  obtain ⟨m0, tell⟩ := say
  simp only [Ops.fake, can_bind] at h
  obtain ⟨r, -, σ, hσ, plan, -, h⟩ := h
  split at h
  swap
  · cases h
  simp only [can_bind] at h
  obtain ⟨_, -, _, -, _, -, _, -, α, -, a, -, u, -, rec, -, h⟩ := h
  split at h
  swap
  · cases h
  simp only [can_bind, can_pure, Option.some.injEq] at h
  obtain ⟨h₁, a₁, ⟨M, c⟩, -, h₂, a₃, out, a₄, χ, -, h₃, a₅, _, -, rfl⟩ := h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, a₁, a₃, a₄, a₅⟩
theorem stage_succ {r} (h : r < R.more) : O.C.stage g s σ f q π (r + 1) =
    (val g (O.C.next (R.more - 1 - r) (O.C.stage g s σ f q π r).1 (π.msgs ⟨r, h⟩)),
      (val g (O.C.ask (R.more - 1 - r) (O.C.stage g s σ f q π r).1), π.msgs ⟨r, h⟩) :: (O.C.stage g s σ f q π r).2) := by
  rw [Chain.stage, dif_pos h]
theorem can_stages (H : Fair O s a b) (x : Extends g T) {k r} {m : Fin k → List R.Ch → R.Msg} {out} (n : r + k = R.more)
    (ha : ∀ (i : Fin k) c, m i c = π.msgs ⟨r + i, by omega⟩)
    (c : Can T (O.C.rounds k m (O.C.stage g s σ f q π r).1 (O.C.stage g s σ f q π r).2) out) :
    out = O.C.stage g s σ f q π R.more ∧ ∀ r' (h : r' < R.more), r ≤ r' →
      Can T (O.C.next (R.more - 1 - r') (O.C.stage g s σ f q π r').1 (π.msgs ⟨r', h⟩)) (O.C.stage g s σ f q π (r' + 1)).1 := by
  induction k generalizing r with
  | zero => cases c; cases n; exact ⟨rfl, fun r' a b => (a.not_ge b).elim⟩
  | succ k ih =>
    simp only [Chain.rounds, can_bind] at c
    obtain ⟨v, a₁, h', b, c⟩ := c
    have : k = R.more - 1 - r := by omega
    subst this
    rw [ha] at b c
    have st : O.C.stage g s σ f q π (r + 1) = (h', (v, π.msgs ⟨r, by omega⟩) :: (O.C.stage g s σ f q π r).2) := by
      rw [stage_succ (by omega), a₁.val (H.ask ..).1 x]; exact congrArg (·, _) (b.val (H.next ..).1 x)
    obtain ⟨i, j⟩ := ih (r := r + 1) (m := fun i => m i.succ) (by omega) (fun i c => by rw [ha]; congr 2; simp; omega) (by rw [st]; exact c)
    refine ⟨i, fun r' h a => ?_⟩
    rcases a.eq_or_lt with rfl | a
    exacts [by rw [st]; exact b, j r' h a]
theorem can_run (H : Fair O s a b) (x : Extends g T) {h} (c : Can T (O.C.replay s σ f q π) h) :
    Can T (O.C.first s σ f π.m0) (O.C.h₁ g s σ f π) ∧
    Can T (O.C.second (O.C.h₁ g s σ f π) π.α (O.C.β g s σ f q π) π.m1) (O.C.stage g s σ f q π 0).1 ∧
    (∀ r (h : r < R.more), Can T (O.C.next (R.more - 1 - r) (O.C.stage g s σ f q π r).1 (π.msgs ⟨r, h⟩)) (O.C.stage g s σ f q π (r + 1)).1) ∧
    Can T (O.C.third (O.C.stage g s σ f q π R.more).1 π.a (O.C.a₀ g s σ f q π)) h := by
  simp only [Chain.replay, can_bind] at c
  obtain ⟨h₁, a₁, ⟨M, c₁⟩, a₂, h₂, a₃, out, a₄, χ, a₅, a₆⟩ := c
  have e₁ : O.C.h₁ g s σ f π = h₁ := a₁.val (H.first ..).1 x
  have e₂ : O.C.c₁ g s σ f π = (M, c₁) := by rw [Chain.c₁, e₁]; exact a₂.val (H.one ..).1 x
  have e₃ : O.C.β g s σ f q π = R.beta s π.m0 M π.α q (S.lift π.c) := by rw [Chain.β, e₂]
  have e₄ : O.C.stage g s σ f q π 0 = (h₂, [(c₁, π.m1)]) := by rw [Chain.stage, e₁, e₂, e₃, a₃.val (H.second ..).1 x]
  obtain ⟨rfl, j⟩ := can_stages (σ := σ) (f := f) (π := π) (q := q) (m := fun r _ => π.msgs r) (out := out) H x (r := 0) (zero_add _)
    (fun i c => by simp) (by rw [e₄]; exact a₄)
  have e₅ : O.C.χ g s σ f q π = χ := a₅.val (H.chi ..).1 x
  exact ⟨e₁ ▸ a₁, by rw [e₁, e₃, e₄]; exact a₃, fun r h => j r h r.zero_le, by rw [Chain.a₀, Chain.φ, e₅]; exact a₆⟩
theorem can_lucky (H : Fair O s a b) (x : Extends g T) {h} (c : Can T (O.C.replay s σ f q π) h) {ε} {D : R.Doom ε} {P}
    (lk : O.C.Lucky g s σ f q π P D) : ∃ (h₁ : O.C.D) (β : _) (d : ℕ → O.C.D) (t : ℕ → List (R.Ch × R.Msg)) (a0 : _) (M : _) (χ : _),
    Can T (O.C.first s σ f π.m0) h₁ ∧ Can T (O.C.second h₁ π.α β π.m1) (d 0) ∧ val g (O.C.one h₁) = M ∧ t 0 = [(M.2, π.m1)] ∧
    (∀ r (h : r < R.more), Can T (O.C.next (R.more - 1 - r) (d r) (π.msgs ⟨r, h⟩)) (d (r + 1)) ∧
      t (r + 1) = (val g (O.C.ask (R.more - 1 - r) (d r)), π.msgs ⟨r, h⟩) :: t r) ∧
    Can T (O.C.third (d R.more) π.a a0) h ∧ val g (O.C.chi (d R.more)) = χ ∧ let A := R.passLine s π.m0 P M.1 π.α β
    R.LuckyLine s π.m0 P M.1 ∨ (∃ r < R.more, D.LuckyAsk s π.m0 A (t r) (val g (O.C.ask (R.more - 1 - r) (d r)))) ∨
      R.LuckyChi s π.m0 A (t R.more) χ ∨ LuckyLast A (R.batch s π.m0 (t R.more) χ) π.a a0 π.c :=
  let ⟨a₁, a₂, a₃, a₄⟩ := can_run H x c
  ⟨_, _, fun r => (O.C.stage g s σ f q π r).1, fun r => (O.C.stage g s σ f q π r).2, _, _, _, a₁, a₂, rfl, rfl,
    fun r h => ⟨a₃ r h, congrArg Prod.snd (stage_succ h)⟩, a₄, rfl, lk⟩
/-- The verifier up to the last digest. -/
def upTo (O : Ops R Z V) (s : R.St) (π : Proof O) : Prog Z V (Option (O.Salt × S.First × S.Tags × O.C.D)) := do
  let σ ← O.salt s π.sent
  let some (f, q) ← O.recover σ π | pure none
  (fun h => some (σ, f, q, h)) <$> O.C.replay s σ f q π.later
theorem verify_eq (π) : O.verify s π = upTo O s π >>= fun o => o.elim (pure false) fun y =>
    (fun c => decide (π.later.c ≠ 0 ∧ c = some π.later.c)) <$> O.C.last y.2.2.2 π.later.ctr := by
  unfold Ops.verify upTo
  rw [LawfulMonad.bind_assoc]; congr 1; funext σ; rw [LawfulMonad.bind_assoc]; congr 1; funext o
  rcases o with _ | ⟨f, q⟩ <;> simp [Chain.accepts]
  rfl
theorem can_upTo {π σ f q h} (c : Can T (upTo O s π) (some (σ, f, q, h))) :
    Can T (O.salt s π.sent) σ ∧ Can T (O.recover σ π) (some (f, q)) ∧ Can T (O.C.replay s σ f q π.later) h := by
  obtain ⟨σ', a, c⟩ := can_bind.1 c
  obtain ⟨o, b, c⟩ := can_bind.1 c
  rcases o with _ | ⟨f', q'⟩
  · cases c
  obtain ⟨h', c, e⟩ := can_map.1 c
  cases e; exact ⟨a, b, c⟩
theorem accepted {π} (c : Can T (O.verify s π) true) : ∃ σ f q h, Can T (O.salt s π.sent) σ ∧ Can T (O.recover σ π) (some (f, q)) ∧
    π.later.c ≠ 0 ∧ Can T (O.C.replay s σ f q π.later) h ∧ Can T (O.C.last h π.later.ctr) (some π.later.c) := by
  rw [verify_eq] at c
  obtain ⟨o, a, c⟩ := can_bind.1 c
  rcases o with _ | ⟨σ, f, q, h⟩
  · cases c
  obtain ⟨v, c, d⟩ := can_map.1 c
  replace d := of_decide_eq_true d
  obtain ⟨d, rfl⟩ := d
  exact ⟨σ, f, q, h, (can_upTo a).1, (can_upTo a).2.1, d, (can_upTo a).2.2, c⟩
/-- A run through programmed points meets none, if the last call after a chain from this statement meets none. -/
theorem apart {o : Z → Bool} (H : Avoids O s o) (hs : ∀ r, (O.salt s r).Calls o 0) {T₀ : Table V} (gr : Grows T₀ T)
    {set : (z : Z) → Option (V z)} {π} (a : ∀ z, o z = false → set z = none)
    (b : ∀ h i, Links' O T s h → (O.C.last h i).Calls (fun z => (set z).isSome) 0)
    (r : look T₀ ((O.verify s π).via fun z => (set z).elim (call z) pure) = some true) : look T₀ (O.verify s π) = some true := by
  have e : (upTo O s π).Calls o 0 := zero_bind (hs _) fun σ => zero_bind (H.recover ..) fun y => by
    rcases y with _ | ⟨f, q⟩
    exacts [trivial, (H.replay ..).map]
  rw [verify_eq] at r ⊢
  rw [via_bind, via_same (fun z k => by rw [a z k]; rfl) e, look_bind] at r
  obtain ⟨y, a, r⟩ := Option.bind_eq_some_iff.1 r
  rw [look_bind, a, Option.bind_some]
  rcases y with _ | ⟨σ, f, q, h⟩
  · exact r
  rwa [Option.elim_some, via_same (o := fun z => (set z).isSome) (fun z k => by rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at k; rw [k]; rfl)
    (b _ _ (replay_links (can_upTo ((Can.of_look a).mono gr)).2.2)).map] at r
/-- The opened leaves are in the table, and the tags follow from them. -/
theorem can_recover (H : Fair O s a b) {σ π f q} (h : Can T (O.recover σ π) (some (f, q))) (x : Extends g T) :
    ∃ (s : S.Leaves S.Seed) (t : S.Tapes),
    (∀ i j, j ≠ part π.later.c i → Can T (O.leaf σ i j (s i j)) (t i j) ∧ (t i j).1 = f.1 i j) ∧
    let r := corrected (rows s t π.later.c) f.2.1 π.later.c
    q = tags r fun k => val g (O.hash σ f.1 k (Shape.label r k)) + form k π.later.c • f.2.2 k := by
  obtain ⟨o, -, h⟩ := can_bind.1 h
  rcases o with _ | s
  · cases h
  obtain ⟨t, a, h⟩ := can_bind.1 h
  obtain ⟨z, b, h⟩ := can_bind.1 h
  have b' := b.val (noDraw_all fun k => (H.hash ..).1) x
  rw [val_all] at b'
  cases h; subst b'
  refine ⟨s, fun i j => t ⟨i, j⟩, fun i j n => ⟨?_, rfl⟩, rfl⟩
  have := can_allD a ⟨i, j⟩
  rwa [if_neg n] at this
end Any

theorem fill_ext (T : Tb cap) : Extends (fill T) T := fun _ _ => fill_eq2
theorem can_H {n z a} : Can T (H n z) a ↔ ∃ v, T z = some v ∧ v.val % 2 ^ n = a := by simp only [H, can_map, can_call]
def prev : Pt → Option ℕ | .second h .. | .inner h _ | .third h _ => some h | _ => none
/-- Digests lead from the first point z to h. -/
inductive From (T : Tb cap) (z : Pt) : ℕ → Prop
  | first {v h} : prev z = none → T z = some v → head z v = some (.inl h) → From T z h
  | next {y h v h'} : From T z h → prev y = some h → T y = some v → head y v = some (.inl h') → From T z h'
theorem From.mono (g : Grows T T') {z h} (a : From T z h) : From T' z h := by
  induction a with
  | first p a b => exact .first p (g _ _ a) b
  | next _ p a b ih => exact .next ih p (g _ _ a) b
theorem From.unique (n : ¬ (links cap).Clash T) {z z' h} (a : From T z h) (a' : From T z' h) : z = z' := by
  induction a with
  | first p a b =>
    cases a' with
    | first p' a' b' => exact Kit.same_pt n a a' b b'
    | next _ p' a' b' => cases Kit.same_pt n a a' b b'; cases p.symm.trans p'
  | next _ p a b ih =>
    cases a' with
    | first p' a' b' => cases Kit.same_pt n a a' b b'; cases p.symm.trans p'
    | next f p' a' b' => cases Kit.same_pt n a a' b b'; cases p.symm.trans p'; exact ih f

namespace Item
variable {x : Item cap}
theorem can_first {σ f m d} (c : Can T (x.O.C.first x.s σ f m) d) :
    ∃ st v, Can T (x.F.stmt x.s) st ∧ T (Hd.pt ⟨x, σ, f⟩ st) = some v ∧ d = (v.val % 2 ^ 256, 0) := by
  obtain ⟨st, a, c⟩ := can_bind.1 c
  obtain ⟨_, c', rfl⟩ := can_map.1 c
  obtain ⟨v, b, rfl⟩ := can_H.1 c'
  exact ⟨st, v, a, b, rfl⟩
theorem can_step {k h m d} (c : Can T (Form.step (z := x.z) k h m) d) : k = 0 ∧ d = (h, 0) ∨ k ≠ 0 ∧
    ∃ v, T (.inner h (sent x.z (x.more - k) m)) = some v ∧ d = (field v 128 256, .ofWord (field v 0 128)) := by
  unfold Form.step at c
  split at c
  · exact .inl ⟨‹_›, c.symm⟩
  obtain ⟨_, c', rfl⟩ := can_map.1 c
  obtain ⟨v, b, rfl⟩ := can_H.1 c'
  exact .inr ⟨‹_›, v, b, by rw [field_mod (by omega), field_mod (by omega)]⟩
theorem can_second {h α β m d} (c : Can T (x.O.C.second h α β m) d) :
    ∃ v, T (.second h.1 (words α) (words β)) = some v ∧ Can T (Form.step (z := x.z) x.more (v.val % 2 ^ 256) m) d := by
  obtain ⟨_, a, c⟩ := can_bind.1 c
  obtain ⟨v, b, rfl⟩ := can_H.1 a
  exact ⟨v, b, c⟩
theorem can_third {h a a0 d} (c : Can T (x.O.C.third h a a0) d) :
    ∃ v, T (.third h.1 (Gf.word a0 :: words a)) = some v ∧ d = (v.val % 2 ^ 256, 0) := by
  obtain ⟨_, c', rfl⟩ := can_map.1 c
  obtain ⟨v, b, rfl⟩ := can_H.1 c'
  exact ⟨v, b, rfl⟩
theorem can_last {h i c} (a : Can T (x.O.C.last h i) (some c)) :
    ∃ v, T (.last h.1 (i.val / 128)) = some v ∧ field v 128 9 = 0 ∧ bits spotNo v = c := by
  obtain ⟨_, a, e⟩ := can_map.1 a
  obtain ⟨v, b, rfl⟩ := can_H.1 a
  split at e
  · next p => exact ⟨v, b, (field_mod (by omega)).symm.trans p.1,
      (bits_mod (fun k => (spotNo_lt k).trans (by omega)) _).symm.trans (Option.some.inj e)⟩
  · cases e
theorem val_one (g : Full cap) (h) : val g (x.O.C.one h) = (x.matrix g h.1, (0 : K)) := by
  refine (val_map ..).trans ?_
  rw [val_all]
  exact Prod.ext (funext₂ fun r k => congrArg Gf.ofWord (field_zero ..).symm) rfl
theorem val_chi (g : Full cap) (h) : val g (x.O.C.chi h) = x.weights g h.1 :=
  (val_all g fun k : x.L.rel.NH => (Gf.ofWord : ℕ → K) <$> H 128 (.weight h.1 (x.F.con k))).trans
    (funext fun k => congrArg Gf.ofWord (field_zero ..).symm)
theorem from_step {z k h m d} (a : From T z h) (c : Can T (Form.step (z := x.z) k h m) d) : From T z d.1 := by
  rcases can_step c with ⟨-, rfl⟩ | ⟨-, v, b, rfl⟩
  exacts [a, .next a rfl b rfl]
theorem from_rounds {z k a h l out} (m : From T z h.1) (c : Can T (x.O.C.rounds k a h l) out) : From T z out.1.1 := by
  induction k generalizing h l with
  | zero => cases c; exact m
  | succ k ih =>
    obtain ⟨_, -, c⟩ := can_bind.1 c
    obtain ⟨_, b, c⟩ := can_bind.1 c
    exact ih (from_step m b) c
variable (x) in
/-- The digest h ends a chain from the statement x. -/
def Tip (T : Tb cap) (h : ℕ) : Prop := ∃ σ f st, Can T (x.F.stmt x.s) st ∧ From T (Hd.pt ⟨x, σ, f⟩ st) h
theorem Tip.mono (g : Grows T T') {h} (t : x.Tip T h) : x.Tip T' h := let ⟨σ, f, st, a, b⟩ := t; ⟨σ, f, st, a.mono g, b.mono g⟩
theorem tip_of {h} (c : Links' x.O T x.s h) : x.Tip T h.1 := by
  obtain ⟨σ, f, _, _, _, _, _, _, _, _, _, _, _, c₁, c₂, c₃, c₄⟩ := c
  obtain ⟨st, v, a₁, a₂, rfl⟩ := can_first c₁
  obtain ⟨v₂, a₃, c₂⟩ := can_second c₂
  obtain ⟨v₃, a₄, rfl⟩ := can_third c₄
  exact ⟨σ, f, st, a₁, .next (from_rounds (from_step (.next (.first rfl a₂ rfl) rfl a₃ rfl) c₂) c₃) rfl a₄ rfl⟩

variable {σ : Word 128} {f : x.S.First} {q : x.S.Tags} {π : x.O.C.Later}
/-- After r further rounds. -/
def Staged (κ : Kit cap) (T : Tb cap) (y : Hd2 cap) (r : ℕ) (d : ℕ × K) (t : Talk) : Prop :=
  ∃ h c a l, κ.Pre T r y h c l ∧ t = (c, a) :: l ∧ Fit y.x.z r a ∧ Can T (Form.step (z := y.x.z) (y.x.more - r) h a) d
theorem Staged.next {y : Hd2 cap} {r d t a d'} (m : Staged κ T y r d t) (hr : r < y.x.more) (fit : Fit y.x.z (r + 1) a)
    (c : Can T (Form.step (z := y.x.z) (y.x.more - 1 - r) d.1 a) d') : Staged κ T y (r + 1) d' ((d.2, a) :: t) := by
  obtain ⟨h, c₀, a₀, l, p, rfl, fa, s⟩ := m
  rcases can_step s with ⟨z, -⟩ | ⟨-, v, s₁, rfl⟩
  · omega
  rw [show y.x.more - (y.x.more - r) = r by omega] at s₁
  exact ⟨_, _, _, _, ⟨h, c₀, a₀, l, v, p, hr, fa, s₁, rfl, rfl, rfl⟩, rfl, fit, by rwa [show y.x.more - (r + 1) = y.x.more - 1 - r by omega]⟩
theorem Staged.luck {y : Hd2 cap} {r d t} (m : Staged κ T y r d t) (hr : r < y.x.more)
    (lk : Rel.Doom.LuckyAsk (S := y.x.S) y.x.L.doom y.x.s () (y.A T) t d.2) : κ.Luck T := by
  obtain ⟨h, c₀, a₀, l, p, rfl, fa, s⟩ := m
  rcases can_step s with ⟨z, -⟩ | ⟨-, v, s₁, rfl⟩
  · omega
  rw [show y.x.more - (y.x.more - r) = r by omega] at s₁
  exact ⟨_, known s₁, .inner p fa (by rw [fill_eq2 s₁]; exact lk)⟩
theorem Staged.last {y : Hd2 cap} {d t} (m : Staged κ T y y.x.more d t) : ∃ c l, κ.Pre T y.x.more y d.1 c l ∧ t = (c, 0) :: l := by
  obtain ⟨h, c, a, l, p, rfl, fa, s⟩ := m
  obtain rfl : a = 0 := funext fun i => fa i (by simp)
  obtain ⟨-, rfl⟩ := (can_step s).resolve_right fun o => o.1 (Nat.sub_self _)
  exact ⟨c, l, p, rfl⟩
theorem can_replay (pl : x.Plain) (rd : κ.Ready T) (fit₀ : Fit x.z 0 π.m1) (fit : ∀ r, Fit x.z (r.val + 1) (π.msgs r))
    (kn : ∀ st, Can T (x.F.stmt x.s) st → κ.Known T x st) {h} (c : Can T (x.O.C.replay x.s σ f q π) h)
    (la : Can T (x.O.C.last h π.ctr) (some π.c))
    (lk : x.O.C.Lucky (fill T) x.s σ f q π (Hd.P T ⟨x, σ, f⟩) x.L.doom) : κ.Luck T := by
  obtain ⟨h₁, β, d, t, a0, M, χ, a₁, a₂, e₂, e₀, a₃, a₄, e₃, lk⟩ := can_lucky pl.fair (fill_ext T) c lk
  cases (val_one ..).symm.trans e₂
  cases (val_chi ..).symm.trans e₃
  obtain ⟨st, v, b₁, b₂, rfl⟩ := can_first a₁
  obtain ⟨v₂, b₃, b₄⟩ := can_second a₂
  obtain ⟨v₃, b₅, rfl⟩ := can_third a₄
  let y : Hd2 cap := ⟨⟨x, σ, f⟩, v.val % 2 ^ 256, π.α, β⟩
  have sa : κ.Start T y.toHd y.h₁ := ⟨st, v, kn st b₁, b₂, rfl⟩
  have j (r) (hr : r ≤ x.more) : Staged κ T y r (d r) (t r) := by
    induction r with
    | zero => exact ⟨_, _, _, _, ⟨sa, ⟨v₂, b₃, rfl⟩, rfl, rfl⟩, e₀, fit₀, b₄⟩
    | succ r ih => exact (a₃ r hr).2 ▸ (ih (by omega)).next hr (fit ⟨r, hr⟩) (a₃ r hr).1
  obtain ⟨c', l', p, e⟩ := (j _ le_rfl).last
  rcases lk with lk | ⟨r, hr, lk⟩ | lk | lk
  · exact ⟨_, rd _ (known b₃) _ (.head _), .line sa lk⟩
  · exact (j r hr.le).luck hr lk
  · exact ⟨_, rd _ (known b₅) _ (.head _), .chi p (e ▸ lk)⟩
  · obtain ⟨u, d₁, d₂, d₃⟩ := can_last la
    refine ⟨_, known d₁, .last (a := π.a) (a0 := a0) p b₅ ((fill_eq2 d₁).symm ▸ d₂) ?_⟩
    rw [fill_eq2 d₁, d₃]; exact e ▸ lk
end Item
end Vrf.Transparency.Bytes
