import Vrf.Ring.Witness.Shared
import Vrf.Ring.Witness.SharedAscon
import Vrf.Ring.Proof.Degree
/-! # Pins for what is built around the proof system: the ring VRF, the extractor's reading and the budgets -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Vrf.Ideal Vrf.Vole Scheme
section
variable {W : Ideal.World} {K X M V Y : Type} (S : Scheme W K X M V) [Fintype K] [Nonempty K] (L : S.Listed)
/-- Pins: a key is uniform and comes with its public key, the output is H′ at the input and the value, an accepted proof gives
H′ at the input and the stated value, and a refused proof, an empty proof or a list that is no ring gives none. -/
theorem vrf_pins (x : X) (m : M) (v : V) (π : S.Pf) :
    (∀ pk : K → V, (∀ k, (S.F k none).prog = pure (pk k)) → (L.vrf Y).keygen = (fun k => (pk k, k)) <$> sample (unif K)) ∧
    (∀ k, (S.F k (some x)).prog = pure v → (L.vrf Y).eval k x = some <$> call (R := S.Hashes Y) (.inr (x, v))) ∧
    (∀ l g r b, L.ring l = some g → (S.T.root g).prog = pure r → S.verify ⟨r, x, m, v⟩ π = pure b →
      (L.vrf Y).verify l x m (some (v, π)) = if b then some <$> call (R := S.Hashes Y) (.inr (x, v)) else pure none) ∧
    (∀ l, (L.vrf Y).verify l x m none = pure none) ∧ ∀ l p, L.ring l = none → (L.vrf Y).verify l x m p = pure none := by
  refine ⟨fun pk h => ?_, fun k h => ?_, fun l g r b e h h' => ?_, fun l => ?_, fun l p e => ?_⟩
  · simp only [h]; rfl
  · simp only [h]; rfl
  · simp only [e, h, up, via_pure, pure_bind, h']; rfl
  · simp only; cases L.ring l <;> rfl
  · simp only [e]
omit [Fintype K] [Nonempty K] in
/-- Pin: the outer hash is a random oracle with uniform answers, beside the proof system's. -/
theorem hashes_pin [Fintype Y] [Nonempty Y] :
    S.hashes Y = Core.beside (Nizk.rom W.env S.ν) (.random fun _ => unif Y) := rfl
end
/-- In the toy scheme, a member's proof verifies with the member's output, which is H′ at its value. -/
theorem toy_run {names : Prop} {σ} (k : Bool × Bool) (m : Bool) : let P := ring names False False σ
    (P.prove k [k.1] () m () >>= fun p => p.1.elim (pure none) (P.verify [k.1] () m)) = P.eval k () ∧
    P.eval k () = some <$> call (R := (pair names False False σ).Hashes Bool) (.inr ((), k.2)) := by
  refine ⟨?_, rfl⟩
  simp [every, Scheme.prove, Scheme.verify, Calc.pure, lists, up, Nizk.own]; rfl

/-! ## Reading the witness -/
theorem selector_inj {t} {c : Fin t → ℕ} {i i' : Digits c} (h : (selector i : Sel c (ZMod 2)) = selector i') : i = i' := by
  funext b
  have := full_selector (K := ZMod 2) i b (i' b)
  rw [h, full_selector, if_pos rfl] at this
  by_contra n; rw [if_neg n] at this; exact one_ne_zero this

theorem chosen {t N} {c : Fin t → ℕ} {place : Digits c → Fin N} {digits : Fin N → Digits c} (onto : ∀ i, place (digits i) = i) {i}
    {P : Digits c → Prop} (h : ∃ j, P j) (e : ∀ j, P j → (selector (digits i) : Sel c (ZMod 2)) = selector j) : place h.choose = i :=
  (congrArg place (selector_inj (e _ h.choose_spec))).symm.trans (onto i)
/-- Pin: on true and on false statements, the table's circuit reads key and place off the wires. -/
theorem tables_read (X M : Type) : ∀ (S : Setup) s w a b c d,
    (S.outer X M).read s a b c d (Sum.elim 0 (Wires.honest s.2.1 s.2.2 w.1.key (S.digits w.2)).write) = some w :=
  fun S s w a b c d => (dif_pos ⟨S.digits w.2, rfl⟩).trans (congrArg some (Prod.ext rfl (chosen S.onto _ fun _ => id)))

/-! ## Budgets -/
/-- Two calls, and then the result. -/
def twoCalls {Q α : Type} {R : Q → Type} (z : Q) (a : α) : Prog Q R α := .ask z fun _ => .ask z fun _ => .ret a
theorem twoCalls_iff {Q α : Type} {R : Q → Type} {z : Q} (r : R z) (a : α) (o : Q → Bool) (n : ℕ) :
    (twoCalls (R := R) z a).Calls o n ↔ (o z → 2 ≤ n) := by
  have : Nonempty (R z) := ⟨r⟩
  cases h : o z <;> simp [twoCalls, Prog.Calls, h]; omega
variable {W : Ideal.World} {K X M V Y B : Type} (S : Scheme W K X M V) {U : ℕ} (pk : Fin U → V) (w : W.Z) (rw : W.R w) (z : S.Z)
  (rz : S.RZ z) (i : Fin U) (x : X) (root p) (m : M) (y : Y) (o : W.Z → Bool) (a h v n q : ℕ)
include pk rw rz
/-- Pins: two calls of one kind fit a budget exactly if it allows two of that kind. Unmarked calls are free. -/
theorem attacker_pin : let two (c : S.Ask U) : S.Attacker U Unit := fun _ => twoCalls c ()
    ((two (.world w)).Fits o a h v n ↔ (o w → 2 ≤ a)) ∧ ((two (.hash z)).Fits o a h v n ↔ 2 ≤ h) ∧
    ((two (.value i x)).Fits o a h v n ↔ 2 ≤ v) ∧ ((two (.prove i root p x m)).Fits o a h v n ↔ 2 ≤ n) := by
  intro two
  have k (c : S.Ask U) (r : c.Reply S) : (two c).Fits o a h v n ↔ (Ask.onWorld o c → 2 ≤ a) ∧ (c.onHash → 2 ≤ h) ∧
      (c.onValue → 2 ≤ v) ∧ (c.onProve → 2 ≤ n) := by
    simp only [← twoCalls_iff r ()]
    exact ⟨fun f => ⟨f.world pk, f.hash pk, f.value pk, f.prove pk⟩, fun f => ⟨fun _ => f.1, fun _ => f.2.1, fun _ => f.2.2.1, fun _ => f.2.2.2⟩⟩
  rw [k _ rw, k _ rz, k _ (pk i), k (.prove ..) none]
  simp [Ask.onWorld, Ask.onHash, Ask.onValue, Ask.onProve]
include y in
theorem forger_pin (d : S.Forgery U) : let two (c : S.Ask U ⊕ X × V) : S.Forger U Y := fun _ => twoCalls c d
    ((two (.inl (.world w))).Fits o a h v n q ↔ (o w → 2 ≤ a)) ∧ ((two (.inl (.hash z))).Fits o a h v n q ↔ 2 ≤ h) ∧
    ((two (.inl (.value i x))).Fits o a h v n q ↔ 2 ≤ v) ∧ ((two (.inl (.prove i root p x m))).Fits o a h v n q ↔ 2 ≤ n) ∧
    ((two (.inr (x, pk i))).Fits o a h v n q ↔ 2 ≤ q) := by
  intro two
  have k (c : S.Ask U ⊕ X × V) (r : Two (Ask.Reply S) (fun _ => Y) c) : (two c).Fits o a h v n q ↔
      (c.elim (Ask.onWorld o) (fun _ => false) = true → 2 ≤ a) ∧ (c.elim Ask.onHash (fun _ => false) = true → 2 ≤ h) ∧
      (c.elim Ask.onValue (fun _ => false) = true → 2 ≤ v) ∧ (c.elim Ask.onProve (fun _ => false) = true → 2 ≤ n) ∧ (c.isRight → 2 ≤ q) := by
    simp only [← twoCalls_iff r d]
    exact ⟨fun f => ⟨f.world pk, f.hash pk, f.value pk, f.prove pk, f.out pk⟩,
      fun f => ⟨fun _ => f.1, fun _ => f.2.1, fun _ => f.2.2.1, fun _ => f.2.2.2.1, fun _ => f.2.2.2.2⟩⟩
  rw [k (.inl _) rw, k (.inl _) rz, k (.inl _) (pk i), k (.inl (.prove ..)) none, k (.inr _) y]
  simp [Ask.onWorld, Ask.onHash, Ask.onValue, Ask.onProve]
include y in
theorem crowd_pin (l : List S.Sub) : let two (c : S.Ask U ⊕ X × V) : S.Crowd U Y := fun _ => twoCalls c l
    ((two (.inl (.world w))).Fits o a h v n q ↔ (o w → 2 ≤ a) ∧ l.length ≤ q) ∧
    ((two (.inl (.hash z))).Fits o a h v n q ↔ 2 ≤ h ∧ l.length ≤ q) ∧ ((two (.inl (.value i x))).Fits o a h v n q ↔ 2 ≤ v ∧ l.length ≤ q) ∧
    ((two (.inl (.prove i root p x m))).Fits o a h v n q ↔ 2 ≤ n ∧ l.length ≤ q) ∧
    ((two (.inr (x, pk i))).Fits o a h v n q ↔ l.length ≤ q) := by
  intro two
  have k (c : S.Ask U ⊕ X × V) (r : Two (Ask.Reply S) (fun _ => Y) c) : (two c).Fits o a h v n q ↔
      (c.elim (Ask.onWorld o) (fun _ => false) = true → 2 ≤ a) ∧ (c.elim Ask.onHash (fun _ => false) = true → 2 ≤ h) ∧
      (c.elim Ask.onValue (fun _ => false) = true → 2 ≤ v) ∧ (c.elim Ask.onProve (fun _ => false) = true → 2 ≤ n) ∧ l.length ≤ q := by
    simp only [← twoCalls_iff r l]
    exact ⟨fun f => ⟨f.world pk, f.hash pk, f.value pk, f.prove pk, f.short pk r r⟩,
      fun f => ⟨fun _ => f.1, fun _ => f.2.1, fun _ => f.2.2.1, fun _ => f.2.2.2.1, fun _ _ _ => f.2.2.2.2⟩⟩
  rw [k (.inl _) rw, k (.inl _) rz, k (.inl _) (pk i), k (.inl (.prove ..)) none, k (.inr _) y]
  simp [Ask.onWorld, Ask.onHash, Ask.onValue, Ask.onProve]
omit pk in
/-- The owner's calls of the public oracles and of the proof system's hashes. Witness/AnyKey.lean has its other counts. -/
theorem owner_pin (c : ℕ) : let two (e : Act W.Z S.Z X V) : S.Owner Y B := twoCalls e []
    ((two (.world w)).Fits o a h q v n c ↔ (o w → 2 ≤ a)) ∧ ((two (.hash z)).Fits o a h q v n c ↔ 2 ≤ h) := by
  intro two
  have k (e : Act W.Z S.Z X V) (r : Act.Reply S Y B e) := twoCalls_iff (R := Act.Reply S Y B) r ([] : List S.Sub)
  exact ⟨⟨fun f => (k (.world w) rw ..).1 f.world, fun f => ⟨(k (.world w) rw ..).2 f, (k (.world w) rw ..).2 nofun, (k (.world w) rw ..).2 nofun, (k (.world w) rw ..).2 nofun,
    fun _ _ => ⟨n.zero_le, nofun⟩⟩⟩, fun f => (k (.hash z) rz ..).1 f.hash rfl, fun f => ⟨(k (.hash z) rz ..).2 nofun, (k (.hash z) rz ..).2 fun _ => f,
    (k (.hash z) rz ..).2 nofun, (k (.hash z) rz ..).2 nofun, fun _ _ => ⟨n.zero_le, nofun⟩⟩⟩
end Vrf.Ring.Witness
