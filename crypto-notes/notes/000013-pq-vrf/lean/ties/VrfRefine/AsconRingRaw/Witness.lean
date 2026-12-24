import VrfRefine.AsconRingRaw.Proof.Owner
import VrfRefine.AsconRingRaw.Proof.Bitwise
import VrfRefine.AsconRing.Witness.Games
/-! # The premises hold together, the crate's module meets them at SHAKE128, and the games can be lost -/
noncomputable section
namespace VrfRefine.AsconRingRaw
open Aeneas Aeneas.Std Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core
open Common hiding Out
open VrfRefine.AsconRing hiding Family Owns Asks truth AnyKey Honest Secret tables logged reaches Unbiased
open VrfRefine.AsconRingHash hiding tables table back cut
open VrfRefine.AsconRingHash (tables)
open VrfRefine.Raw (Mean Under)
open Fips204.Keccak (shake128)
open Vrf.Vole (val)
variable {L : ℕ}

/-- Some cutter only moves bits. -/
theorem cutter_exists : ∃ κ : Cutter, κ.Bitwise := bitwise
/-- The first L bytes of SHAKE128. -/
def shake (L : ℕ) (s : Bytes) (i : Fin L) : Fin 256 := shake128 s i
/-- The tables read the first 9,624 bytes alone. -/
theorem tables_prefix {F F' : Bytes → AsconRingHash.Stream} (a : ∀ s, ∀ i < 9624, F s i = F' s i) :
    ∃ f f', tables F .Shake f = tables F' .Shake f' := by
  obtain ⟨κ, -⟩ := cutter_exists
  let t (c : (blocks κ.ω).Call) := cut κ (.inl (.inr c)) (F ((use c.1 c.2).elim [] Use.string))
  have u (b j x) (h : use b j = some x) : t ⟨b, j⟩ = κ.e b j x h (bits (F x.string)) := by
    refine (cut_hash h _).trans ?_
    rw [h]; rfl
  obtain ⟨f, e⟩ := κ.cuts F t u
  obtain ⟨f', e'⟩ := κ.cuts F' t fun b j x h => (u b j x h).trans
    (congrArg _ (funext fun i => congrArg (·.val.testBit (i % 8)) (a x.string (i / 8) (by omega))))
  refine ⟨f, f', ?_⟩
  show Tables.mk _ (tables F .Shake f).g _ = ⟨_, (tables F' .Shake f').g, _⟩
  rw [e, e']
  refine congrArg₂ (Tables.mk · _ ·) (funext fun x => ?_) (funext₃ fun x v i => a _ _ (by omega))
  exact congrArg (fun l => Code.block (Code.number (List.ofFn l)) 0) (funext fun i : Fin 40 => a _ (0 + i) (by omega))
theorem crate_at_shake (hL : 9624 ≤ L) (fill) : Computes crate .Shake (tables (stream ∘ shake L) .Shake fill) :=
  let ⟨f, _, e⟩ := tables_prefix (F := shake128) (F' := stream ∘ shake L) fun s i h =>
    (show stream (shake L s) i = _ from dif_pos (h.trans_le hL)).symm
  refill (e ▸ joins.1 .Shake f) fill
/-- Every G has outside calls, for every filling, and at SHAKE128 they may be the crate's own. -/
theorem family_met (hL : 9624 ≤ L) : ∃ X : (Bytes → Fin L → Fin 256) → Ext, Family X ∧ X (shake L) = crate ∧
    ∀ G fill, Computes (X G) .Shake (tables (stream ∘ G) .Shake fill) := by
  let fill : (z : Point) → z.Ans := fun _ => Classical.arbitrary _
  choose X h using fun G : Bytes → Fin L → Fin 256 => computes_met .Shake (tables (stream ∘ G) .Shake fill)
  have k (G f) : Computes (if G = shake L then crate else X G) .Shake (tables (stream ∘ G) .Shake f) := by
    split
    exacts [‹G = _› ▸ crate_at_shake hL f, refill (h G) f]
  exact ⟨_, fun G => ⟨fill, k G fill⟩, if_pos rfl, k⟩
/-- The true output exists. At G it is the output of a key with the public key k, in the tables of G. -/
theorem truth_pinned (κ : Cutter) : (∀ y, NoDraw ((bridge κ L).read y)) ∧
    (9624 ≤ L → ∀ still (G : Bytes → Fin L → Fin 256) fill k x, let T := tables (stream ∘ G) .Shake fill
      let y := val G ((truth κ still).at' k x)
      (∃ s, T.pk s = strings.pk k ∧ y = some (T.eval s (input x))) ∨ (∀ s, T.pk s ≠ strings.pk k) ∧ y = none) := by
  refine ⟨Raw.Proof.noDraw_read, fun hL still G fill k x => ?_⟩
  intro T y
  let rest (z) : Calls κ.ω z := Classical.arbitrary _
  have H (a) : at' κ G rest (.inl (.inl (.inl a))) = T.H a := table_at hL G rest (y := .inl (.inl (.inl a))) rfl
  have o (a) : at' κ G rest (.inr a) = T.out a.1 a.2 := table_at hL G rest (y := .inr a) rfl
  have F (s a) : val (fun z => at' κ G rest (.inl (.inl z))) (design.F s a).prog = asconF s.key (T.H a) := congrArg _ (H a)
  have e : y = _ := (truth_at still G rest k x).trans (val_truth ..)
  simp only [output, F, o] at e
  split at e
  · rename_i h
    obtain ⟨s, -, c⟩ := List.mem_map.1 h.choose_spec
    exact .inl ⟨_, (Prod.mk.inj c).1 ▸ (Prod.mk.inj c).2, e⟩
  · rename_i h
    exact .inr ⟨fun s c => h ⟨s, List.mem_map.2 ⟨s, by simp, congrArg _ c⟩⟩, e⟩
/-- Each string of the crate has the kind of its call, and a call of the outer hash is not free. -/
theorem kinds_pinned : (∀ x, kind (Use.point x).string = 0) ∧ (∀ b j x, use b j = some x → kind x.string = 1) ∧
    (∀ x v, kind (Use.output x v).string = 2) ∧ ∀ x v a h n,
      ¬ Owns (L := L) (fun _ => do let _ ← call (R := Long L) (Use.output x v).string; pure []) a h 0 n :=
  ⟨fun x => kind_named (y := .inl (.inl (.inl x))) rfl, fun b j _ h => kind_named (y := .inl (.inr ⟨b, j⟩)) h, fun _ _ => rfl,
    fun _ _ _ _ _ u => Nat.not_succ_le_zero 0 u.2.2.1.1⟩
/-- A call on a string of the outer hash is written down as a try, with the output in the tables of G. -/
theorem tries_pinned {B : Type} (μ : PMF B) (G : Bytes → Fin L → Fin 256) (fill x v e) : fixed G (logged μ (.inl (Use.output x v).string) e) =
    .pure (G (Use.output x v).string, .tried x ((tables (stream ∘ G) .Shake fill).out x v) :: e) := by
  refine congrArg (fun e => PMF.pure (G _, e)) ((dif_pos ⟨(x, v), rfl⟩).trans ?_)
  rw [out_choose (a := (x, v))]; rfl
/-- For a goal that reads no event and an owner that returns the claims l, the value is 1 or 0 as the goal holds of the outputs
that c accepts. -/
theorem reaches_pinned (κ : Cutter) {B : Type} (c : strings.Code) (G : Bytes → Fin L → Fin 256) (μ : PMF B) (P) (l : List strings.Claim) :
    reaches κ c G μ (fun _ => P) (pure l) = if P (l.filterMap fun d =>
      (c.verify d.1 d.2.1 d.2.2.1 d.2.2.2).map (⟨d.1.map strings.pk, input d.2.1, ·⟩)) then 1 else 0 := by
  rw [reaches, Vrf.Math.fixed_pr, Vrf.Math.fixed_map, pure_bind, serve_seq, Vrf.Math.fixed_seq, PMF.map_bind]
  simp only [serve_pure, Vrf.Math.fixed_pure, PMF.pure_map, PMF.bind_const, PMF.pure_apply, eq_iff_iff, true_iff]
  split <;> rfl
/-- Control: answers with no byte do not give the model's tables. -/
theorem short_unsound (κ : Cutter) (k) : ¬ (cells κ 0).Sound (coins 0) (fun y => unif (Calls κ.ω y)) k := fun h => by
  let y : ((Option In ⊕ Empty) ⊕ Σ b : Hash, Fin b.calls) ⊕ In × Vrf.Ring.Block := .inr (input empty, 0)
  have e := h.law ⟨y, nofun⟩
  have m : [⟨y, fun _ => 1⟩] ∈ (Raw.drawn (fun y => unif (Calls κ.ω y)) [y]).support := by
    refine (PMF.mem_support_bind_iff ..).2 ⟨⟨y, fun _ => 1⟩, (PMF.mem_support_map_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩, ?_⟩
    exact (PMF.mem_support_pure_iff ..).2 rfl
  obtain ⟨l, -, c⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ m :)
  exact absurd (congrFun (eq_of_heq (Sigma.mk.inj (List.cons.inj c).1).2) 0) (show (0 : Fin 256) ≠ 1 by decide)
/-- Control: code whose verifier accepts all loses the game exceeds at every G, to an attacker with no call. -/
theorem accepting_loses : ∃ (c : strings.Code) (A : Unit → Prog _ (Long L) (List strings.Claim)), Owns A 0 0 0 1 ∧
    ∀ p < 1, ¬ Under (coins L) (fun G => (c.ring (Long L)).exceeds (.fixed G) A) p := by
  let c : strings.Code := ⟨.pure (fun _ => 0, fun _ => 0), fun _ _ => none, fun _ _ _ _ _ => .pure (none, ()), fun _ _ _ _ => some 0⟩
  refine ⟨c, fun _ => pure [([], empty, empty, empty)], ⟨trivial, trivial, trivial, le_refl 1⟩, fun p hp ⟨f, p', a, b, d⟩ => ?_⟩
  have e (G) : 1 ≤ f G := le_of_eq_of_le (Eq.symm <| (Vrf.Math.pr_pure ..).trans (if_pos ⟨⟨empty, fun _ m => List.mem_singleton.1 m ▸ rfl⟩, by simp [c]⟩)) (a G)
  let _ : ∀ s, MeasurableSpace (Long L s) := fun _ => ⊤
  have := MeasureTheory.integral_mono (MeasureTheory.integrable_const (1 : ℝ)) b.1 e
  rw [b.2] at this
  simp at this; linarith
/-- Control: before such code an owner with no call gets the output 0 accepted at every G, and not before the crate. More outputs do
not spoil this goal. -/
theorem accepting_reaches (κ : Cutter) {B : Type} (μ : PMF B) (c : strings.Code) (G : Bytes → Fin L → Fin 256) :
    let Φ : Goal In Vrf.Ring.Block Out B := fun _ l => ∃ o ∈ l, o.y = 0
    let A : Owner L B (List strings.Claim) := pure [([], empty, empty, empty)]
    Φ.Grows ∧ reaches κ { c with verify := fun _ _ _ _ => some (0 : Out) } G μ Φ A = 1 ∧
      (9624 ≤ L → ∀ X, Family X → reaches κ (code (X G) .Shake) G μ Φ A = 0) := by
  refine ⟨fun _ _ _ s ⟨o, m, e⟩ => ⟨o, s m, e⟩, (reaches_pinned ..).trans (if_pos ⟨_, List.mem_cons_self, rfl⟩),
    fun hL X hX => (reaches_pinned ..).trans (if_neg ?_)⟩
  have z : (code (X G) .Shake).verify [] empty empty empty = none := by_contra fun n =>
    n (((code_fits single (computes_at (κ := κ) hL hX G fun _ => Classical.arbitrary _)).sound _ _ _ _ n).trans (read_empty _ _ _ _))
  simp [z]
end VrfRefine.AsconRingRaw
