import VrfRefine.Rotatable.Witness.Reads
/-! # The limits, sizes and terms of the games -/
noncomputable section
namespace VrfRefine.Rotatable.Witness
open Classical Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes)
open Play
variable {cap : ℕ}
/-- The server's limits. -/
theorem large_iff (D) (sk sk' : Octets) (xs : Slice Octets) (y y' : Slice keys.Label) : ¬ (Task.key sk).large D ∧
    ((Task.labels sk xs).large D ↔ D < xs.val.length) ∧ ((Task.rotation sk sk' y y').large D ↔ 2 ^ 20 < y.val.length) := ⟨id, .rfl, .rfl⟩
/-- The error of hiding at 2^64 calls and 2^30 orders of up to 2^16 names. -/
theorem leak_size : leak (2 ^ 16) 2 (2 ^ 64) (2 ^ 30) ≤ 1 / 2 ^ 62 := by
  have c : ((2 ^ 30 : ℕ).choose (2 + 1) : ℝ) ≤ (2 ^ 30) ^ 3 := by exact_mod_cast Nat.choose_le_pow _ _
  simp only [leak, most, show 384 = 192 + 192 from rfl, pow_add]
  generalize ((2 ^ 30 : ℕ).choose (2 + 1) : ℝ) = x at *
  norm_num at *; linarith
/-- One key named twice does not break binding. -/
theorem binds_one (long s) (k : Key long) : binds (cap := cap) long (pure [(s, k, k)]) = 0 := by
  refine Vrf.Nizk.pr_zero _ ?_
  rw [pure_bind]
  simp only [Vrf.Core.anyOf, List.foldr, ne_eq, not_true, false_and]
  exact Hop.leaves_bind (Hop.leaves_map (P := fun p : Prop => ¬ p) _ fun _ => id) fun _ a => show ¬ (_ ∨ False) from fun o => o.elim a id
/-- What an accepted claim means. -/
theorem holds_read (g : Table cap) (long ks) (pk pk' : Octets) (xs : Slice Octets) (y y' : Slice keys.Label) (v) :
    (Vrf.Vole.val g ((Task.labels pk xs).holds long ks v) ↔ ∃ p ∈ Vrf.Vole.val g (readPub (bytes pk.val)), ∃ k ∈ ks, Nets.E k p.h = p.c ∧
      v = xs.val.map fun x => Vrf.Vole.val g (eval (k, p) (bytes x.val))) ∧
    (Vrf.Vole.val g ((Task.rotation pk pk' y y').holds long ks v) ↔ ∃ p ∈ Vrf.Vole.val g (readPub (bytes pk.val)), ∃ p' ∈ Vrf.Vole.val g (readPub (bytes pk'.val)),
      ∃ k ∈ ks, ∃ k' ∈ ks, Nets.E k p.h = p.c ∧ Nets.E k' p'.h = p'.c ∧ p.odd ≠ p'.odd ∧
      y'.val.map lab = (y.val.map lab).map (relabel (k, p) (k', p'))) := by
  constructor
  · simp only [Task.holds, val_bind, val_pure, val_mapM, List.map_map, eval, val_map]; rfl
  · simp only [Task.holds, val_bind, val_pure]; rfl
/-- The two terms of hiding are the model's ideal game and its guess. -/
theorem hiding_read (D h t) (B : Client cap) : let Γ := system (cap := cap) h D t (2 ^ 32)
    simulated D h t B = (Env.random (law cap)).Pr (Hop.raise ((·.1.1) <$> Γ.ideal false (Γ.forget (asker D B)))) ∧
    recovers D h t B = (Env.random (law cap)).Pr (Hop.raise (Prod.fst <$> Γ.ideal true (Γ.guessed (asker D B)))) := ⟨rfl, rfl⟩
/-- The budget of an attacker. -/
theorem within_iff (D) (A : Run cap (List Item)) (q m) : Within D A q m ↔ D ≤ 2 ^ 16 ∧ Law.Calls (fun _ => true) A q ∧
    Leaves (fun l => l.length ≤ m ∧ ∀ c ∈ l, c.2.1.names ≤ D ∨ 2 ^ 16 < c.2.1.names) A := .rfl
/-- An attacker with one hash call and one proof for one name is within the budget 1, 1, and within no smaller one. -/
theorem within_met (long z) (pk π : Octets) (xs : Slice Octets) (n : xs.val.length = 1) :
    let A : Run cap (List Item) := (fun _ => [(long, .labels pk xs, π)]) <$> call z
    Within 1 A 1 1 ∧ ¬ Within 1 A 0 1 ∧ ¬ Within 1 A 1 0 ∧ ¬ Within 0 A 1 1 :=
  ⟨⟨by omega, lawCalls_map _ (Hop.calls_one z), Hop.leaves_map _ fun _ => ⟨le_rfl, List.forall_mem_singleton.2 (.inl n.le)⟩⟩,
    fun h => Nat.not_succ_le_zero 0 h.2.1.1, fun h => absurd (h.2.2 0).1 (by simp),
    fun h => absurd (List.forall_mem_singleton.1 (h.2.2 0).2) (by simp [Task.names, n])⟩
/-- A new rotator keeps itself, and so does one with other working memory, but not one with another key. -/
theorem keeps (r : rotation.Rotator) (v k) : Keeps r r ∧ Keeps r { r with trace := { r.trace with values := v } } ∧
    (Keeps r { r with new := k } → k = r.new) := ⟨rfl, rfl, fun h => congrArg rotation.Rotator.new h⟩
/-- What the simulator is told, and what goes before the proof. -/
theorem order_read (g : Table cap) (long) (sk sk' : Octets) (xs : Slice Octets) (y y' : Slice keys.Label) (k k')
    (e : Vrf.Vole.val g (readSecret long (bytes sk.val)) = some k) (e' : Vrf.Vole.val g (readSecret long (bytes sk'.val)) = some k') :
    Vrf.Vole.val g (order (long, .key sk)) = some ((long, .key k.2), ⟨long, k.1, k.1⟩, []) ∧
    Vrf.Vole.val g (order (long, .labels sk xs)) = some ((long, .labels k.2 (xs.val.map fun x =>
      (Vrf.Vole.val g (input (bytes x.val)), Vrf.Vole.val g (eval k (bytes x.val))))), ⟨long, k.1, k.1⟩,
      xs.val.flatMap fun x => le 40 (num320 (Vrf.Vole.val g (eval k (bytes x.val))))) ∧
    (y.val.length = y'.val.length → Vrf.Vole.val g (order (long, .rotation sk sk' y y')) =
      some ((long, .rotation k.2 k'.2 ((y.val.map lab).zip (y'.val.map lab))), ⟨long, k.1, k'.1⟩, [])) := by
  refine ⟨?_, ?_, fun l => ?_⟩
  · simp only [order, val_map, e, Option.map_some]
  · simp only [order, val_bind, val_pure, val_mapM, e, Option.map_some, List.map_map, List.flatMap_map, eval, val_map]; rfl
  · simp only [order, val_bind, val_pure, e, e', Option.bind_some, if_pos l]
/-- The client's hash calls are passed on, and an order within the limits asks the model's prover once. -/
theorem asker_read (D) : (∀ a, asker (cap := cap) D (pure a) = pure a) ∧
    (∀ z k, asker D (call (R := Two (Ans cap) fun _ => Option Bytes) (.inl z) >>= k) = call (Vrf.Nizk.Ask.hash z) >>= fun v => asker D (k v)) ∧
    ∀ o k, (o.2.large D → asker D (call (R := Two (Ans cap) fun _ => Option Bytes) (.inr o) >>= k) = asker D (k none)) ∧
      (¬ o.2.large D → asker D (call (R := Two (Ans cap) fun _ => Option Bytes) (.inr o) >>= k) = Vrf.Nizk.Ask.own (order o) >>= fun c =>
        c.elim (asker D (k none)) fun c => call (Vrf.Nizk.Ask.prove c.1 c.2.1) >>= fun r => asker D (k (r.map (c.2.2 ++ ·)))) := by
  refine ⟨fun _ => rfl, fun _ _ => ?_, fun _ _ => ⟨fun n => ?_, fun n => ?_⟩⟩ <;> rw [asker, via_bind, via_call]
  · rfl
  · simp only [if_pos n, pure_bind]; rfl
  · simp only [if_neg n]
    refine (LawfulMonad.bind_assoc ..).trans (bind_congr fun c => ?_)
    cases c
    · rfl
    · simp only [Option.elim_some, bind_map_left]; rfl
end VrfRefine.Rotatable.Witness
