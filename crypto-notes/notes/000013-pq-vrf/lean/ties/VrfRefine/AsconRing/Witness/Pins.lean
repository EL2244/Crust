import VrfRefine.AsconRing.Witness.Games
import VrfRefine.AsconRing.Witness.Runs
/-! # Pins: the counts of calls, and the owner's game -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas.Std Classical Common Function Vrf.Ring Vrf.Ring.Code MeasureTheory
open Vrf.Core hiding table
open Vrf.Vole (val)
variable {ω : setup.Outputs lanes In Bytes}
/-- Makes the calls of the list, and returns v. -/
def calling {Q α : Type} {R : Q → Type} (l : List Q) (v : α) : Prog Q R α := l.foldr (fun y p => .ask y fun _ => p) (.ret v)
theorem calling_calls {Q α : Type} {R : Q → Type} [∀ y, Nonempty (R y)] (l : List Q) (v : α) (o m) :
    (calling (R := R) l v).Calls o m ↔ l.countP o ≤ m := by
  induction l generalizing m with
  | nil => simp [calling, Prog.Calls]
  | cons y l ih =>
    refine (and_congr_right fun _ => (forall_const _).trans (ih _)).trans ?_
    cases e : o y <;> simp [e]
    omega
theorem calling_leaves {Q α : Type} {R : Q → Type} [∀ y, Nonempty (R y)] (l : List Q) (v : α) (P) :
    Leaves P (calling (R := R) l v) ↔ P v := by
  induction l with
  | nil => rfl
  | cons y l ih => exact (forall_const _).trans ih
/-- Each count bounds the calls of its own kind, and no others. There are calls of each kind. -/
theorem budget_pins (ω) : (Nonempty (blocks ω).Call ∧ Nonempty (In × Block)) ∧ ∀ x z w a h q n,
    (∀ i j k l, Owns (ω := ω) (fun _ => calling (.replicate i (.inl (.inl (.inl x))) ++ .replicate j (.inl (.inr z)) ++
      .replicate k (.inr w)) l) a h q n ↔ i ≤ a ∧ j ≤ h ∧ k ≤ q ∧ l.length ≤ n) ∧
    ∀ (I C : Type) (RC : C → Type) [∀ c, Nonempty (RC c)] (c : C) (i j k m : I → ℕ),
      Asks (ω := ω) (RC := RC) (fun s => calling (.replicate (i s) (.inl (.inl (.inl (.inl x)))) ++ .replicate (j s) (.inl (.inl (.inr z))) ++
        .replicate (k s) (.inl (.inr w)) ++ .replicate (m s) (.inr c)) ()) a h q n ↔ ∀ s, i s ≤ a ∧ j s ≤ h ∧ k s ≤ q ∧ m s ≤ n := by
  refine ⟨⟨⟨⟨Setup.Hash.grind 0 ⟨0, Nat.two_pow_pos 32⟩, ⟨0, Nat.one_pos⟩⟩⟩, ⟨input empty, 0⟩⟩, fun x z w a h q n => ⟨fun i j k l => ?_, fun I C RC _ c i j k m => ?_⟩⟩
  · simp [Owns, Short, calling_calls, calling_leaves, List.countP_replicate, second]
  · have : ∀ y, Nonempty (Two (Calls ω) RC y) := fun y => by cases y <;> infer_instance
    simp [Asks, calling_calls, List.countP_replicate, second]

theorem val_check_eq {O : Vrf.Ideal.World} {K X M V Y : Type} (S : Vrf.Ring.Scheme O K X M V) (t : (z : _) → S.Hashes Y z)
    [Fintype K] [Nonempty K] (L : S.Listed) (c : (L.vrf Y).Claim) : val t ((L.vrf Y).check c) =
      (L.sub c).bind fun u => if passes S t u then some (t (.inr (u.x, u.v))) else none := by
  obtain ⟨l, x, m, π⟩ := c
  simp only [Vrf.Core.Ring.check, Scheme.Listed.sub]
  split
  · rename_i g v π e
    simp only [e, Vrf.Vole.val_bind, Vrf.Vole.val_ite, Option.bind_some, Option.map_some, passes]
    rfl
  · rename_i p _ _ e
    rcases j : L.ring l with _ | g
    · rfl
    · rcases p with _ | ⟨v, p⟩
      exacts [rfl, (e _ _ _ j rfl).elim]
theorem passes_owned (t : Tabs ω) (u : design.Sub) :
    passes (owned ω) t ⟨u.ring, u.x, u.m, u.v, u.π, ()⟩ = passes design (under t) u := by
  simp only [passes, Vrf.Vole.val_bind, up, Vrf.Vole.val_via]
  exact val_recut design _ _ _ (fun _ => rfl) (under_hash t) _ _
/-- Code whose verifier gives the model's verdict at the tables t. -/
def modelled (c : strings.Code) (t : (y : _) → Calls ω y) : strings.Code := { c with
  verify := fun l x m π => val (fun z => val t (run ω z)) (model.check (strings.claim (l, x, m, π))) }
/-- With the model's verdict in place of the code's, the mean of the game is the value of the model's game, for all goals. -/
theorem reaches_model {B} (c : strings.Code) (β : PMF B) (Φ : Goal In Block Out B) (A : (owned ω).Owns Out B (List strings.Claim)) :
    ∫ t, reaches (modelled c t) t β Φ A ∂uniform ω = (owned ω).reaches β Φ (show Prog _ _ _ from List.filterMap (sub ω) <$> A) := by
  have m := (Proof.means _ (Calls ω)).2 (fun y => unif (Calls ω y)) ((fun r => Φ r.2 ((owned ω).outputs r.1)) <$>
    ((owned ω).accepted (show Prog _ _ _ from List.filterMap (sub ω) <$> A)).serve (logged (owned ω) β) [])
  rw [reaches_eq, Env.Pr, hashes_random (owned ω) (fun y => unif (Calls ω y)) (fun _ => unif_inst) (fun _ => unif_inst) fun _ => unif_inst]
  refine Eq.trans (congrArg _ (funext fun t => ?_)) m.2.symm
  rw [reaches, Scheme.accepted, Vrf.Math.fixed_pr, Vrf.Math.fixed_pr]
  erw [bind_map_left, serve_seq, serve_seq, _root_.map_bind, _root_.map_bind, Vrf.Math.fixed_seq, Vrf.Math.fixed_seq]
  refine congrArg (fun f => (PMF.bind _ f True).toReal) (funext fun r => ?_)
  obtain ⟨e, k⟩ := fixed_announce (owned ω) β t (r.1.filterMap (sub ω)) r.2
  simp only [serve_seq, serve_map, serve_pure, Vrf.Math.fixed_map, Vrf.Math.fixed_seq]
  erw [k, PMF.pure_bind, PMF.pure_bind, fixed_accept (owned ω) β t (fun _ => trivial) owned_plain, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  refine congrArg (fun o => PMF.pure (Φ e o)) ?_
  simp only [Scheme.outputs, List.map_filterMap, List.filterMap_filterMap]
  refine List.filterMap_congr fun d _ => ?_
  erw [show (modelled c t).verify d.1 d.2.1 d.2.2.1 d.2.2.2 = _ from val_check_eq design (under t) rings (strings.claim d), sub]
  rcases e₁ : rings.sub (strings.claim d) with _ | u
  · rfl
  · simp only [Option.bind_some, Option.map_some, id, passes_owned]
    split
    · exact congrArg some (congrArg₂ (Output.mk · · _) (keys_eq (rings.sub_eq e₁).1) (rings.sub_eq e₁).2.1).symm
    · rfl
theorem fixed_owner {O : Vrf.Ideal.World} {K X M V Y B D : Type} (S : Vrf.Ring.Scheme O K X M V) (t : (z : _) → S.Hashes Y z) (b : B)
    (p z x v k) (d : D) (s : D → Option S.Sub) : fixed t ((do
      let l ← calling (R := Scheme.Act.Reply S Y B) [.world p, .hash z, .out x v, .show k, .coin] [d]
      let _ ← forEach (l.filterMap s) S.announce; pure l).serve (logged S (.pure b)) []) =
    let early := [.coin b, .shown k, .tried x (t (.inr (x, v)))]
    .pure ([d], (s d).elim early fun u => .tried u.x (t (.inr (u.x, u.v))) :: ((S.T.keys u.ring).map .shown).reverse ++ early) := by
  extract_lets early
  have shows (l : List V) (e : List (Event X V Y B)) : (forEach l fun k => S.act (Y := Y) (B := B) (.show k)).serve (logged S (.pure b)) e =
      pure (l.map fun _ => (), (l.map .shown).reverse ++ e) := by
    induction l generalizing e with
    | nil => rfl
    | cons k l ih =>
      rw [Vrf.Ring.forEach_cons, serve_seq, Scheme.act, serve_call, logged, pure_bind, serve_seq, ih]
      simp only [List.map_cons, List.reverse_cons, List.append_assoc]; rfl
  rw [serve_seq, Vrf.Math.fixed_seq, show fixed t ((calling (R := Scheme.Act.Reply S Y B) [.world p, .hash z, .out x v, .show k, .coin] [d]).serve
      (logged S (.pure b)) []) = .pure ([d], early) from PMF.pure_bind .., PMF.pure_bind]
  cases e : s d <;> simp only [List.filterMap_cons, e, List.filterMap_nil, Vrf.Ring.forEach_cons, Scheme.announce, serve_seq, shows, pure_bind] <;> rfl
/-- An owner calls each oracle, shows a key and takes a coin. The goal reads these events, then the keys and the value of the claim
if it parses, and the output if the code accepts. -/
theorem reaches_pins {B} (c : strings.Code) (t : Tabs ω) (b : B) (Φ : Goal In Block Out B) (p z x v k) (d : strings.Claim) :
    let early := [.coin b, .shown k, .tried x (t (.inr (x, v)))]
    reaches c t (.pure b) Φ (calling [.world p, .hash z, .out x v, .show k, .coin] [d]) = if Φ
      ((sub ω d).elim early fun u => .tried (input d.2.1) (t (.inr (input d.2.1, u.v))) :: (d.1.map fun k => .shown (strings.pk k)).reverse ++ early)
      ((c.verify d.1 d.2.1 d.2.2.1 d.2.2.2).elim [] fun y => [⟨d.1.map strings.pk, input d.2.1, y⟩]) then 1 else 0 := by
  intro early
  rw [← Vrf.Math.pr_pure (.fixed t), reaches, Vrf.Math.fixed_pr, Vrf.Math.fixed_pr, Vrf.Math.fixed_map, fixed_owner (owned ω), PMF.pure_map]
  refine congrArg (fun p : Prop => (PMF.pure p True).toReal) (congrArg₂ Φ ?_ ?_)
  · rcases e : sub ω d with _ | u
    · rfl
    obtain ⟨u, e₁, rfl⟩ := Option.map_eq_some_iff.1 e
    have h₁ : design.T.keys u.ring = d.1.map strings.pk := keys_eq (rings.sub_eq e₁).1
    have h₂ : u.x = input d.2.1 := (rings.sub_eq e₁).2.1
    simp only [Option.elim_some, h₁, h₂, List.map_map, comp_def, early]
  · cases j : c.verify d.1 d.2.1 d.2.2.1 d.2.2.2 <;> simp [j]
theorem ring_some {N : ℕ} {O} {l : List Block} (h : l.length = N) : ∃ R, (Vrf.Ring.table O Block N).spelled l = some R := by
  subst h; exact ⟨_, ring_of (List.ofFn_get l)⟩
/-- A claim parses if its ring has 1,024 keys and its string decodes, and some string does. -/
theorem sub_pins (ω) : (∀ d, (sub ω d).map (·.v) = if d.1.length = 1024 then (decode (Rust.bytes d.2.2.2.val)).map (·.1) else none) ∧
    ∃ π : Slice U8, decode (Rust.bytes π.val) ≠ none := by
  refine ⟨fun d => ?_, ?_⟩
  · simp only [sub, Scheme.Listed.sub, Wire.claim, Option.map_map]
    split
    · rename_i h
      obtain ⟨R, e⟩ : ∃ R, rings.ring (d.1.map strings.pk) = some R := ring_some (N := 1024) ((List.length_map _).trans h)
      rw [e, read_eq (b := d.2.2.2) rfl]
      cases decode (Rust.bytes d.2.2.2.val) <;> rfl
    · rename_i h
      rw [show rings.ring (d.1.map strings.pk) = none from ring_none (N := 1024) (by simpa using h)]; rfl
  · obtain ⟨X, T, k, s, R, c, b, y, h1, h2, h3, -, h5⟩ := honest_run .Shake
    have v := verifies (X := X) s R b.to_slice h1 h2 h3
    rw [h5, WP.spec_ok] at v
    exact ⟨b.to_slice, fun e => by dsimp only at v; rw [Tables.verify, e] at v; cases v⟩
/-- Control: before a verifier that accepts all strings, an owner with no call has an output for sure. -/
theorem lax_reaches (c : strings.Code) (t : Tabs ω) (y : Option Out) (d : strings.Claim) :
    reaches { c with verify := fun _ _ _ _ => y } t (.pure ()) (fun _ o => o ≠ []) (pure [d]) = if y = none then 0 else 1 := by
  obtain ⟨e, k⟩ := fixed_announce (owned ω) (Y := Out) (.pure ()) t ([d].filterMap (sub ω)) []
  rw [reaches, Vrf.Math.fixed_pr, Vrf.Math.fixed_map, pure_bind, serve_seq, Vrf.Math.fixed_seq, k, PMF.pure_bind, serve_pure,
    Vrf.Math.fixed_pure, PMF.pure_map]
  cases y <;> simp
end VrfRefine.AsconRing
