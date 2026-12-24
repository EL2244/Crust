import Wallet.CompressingRingRoute
import Premises.Guess
import Premises.Pool
/-! Witnesses and broken variants for guess, TxidRuns.once, backed, Pool.tr, finds, founded, sweep and sweep_back. -/
open Classical
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace WitnessLedger.Toy
open Par Tm
/-! guess -/
def φ3 (Y : ℕ → ℕ) : P.File := ⟨2, 3, Y, fun _ => z 1, z 2, fun _ => none⟩
def o3 (Y : ℕ → ℕ) : P.Opening := ⟨(φ3 Y).kd, 3, 4, 5, 6, 10, 0⟩
def W3 (Y : ℕ → ℕ) : View P := ⟨1, [(⟨0, ⟨⟨0, 2, 1, 0, [], [], [], []⟩, 0, 1, z 0, fun _ => (o3 Y).nf 0, fun _ => 0, []⟩⟩, fun _ => ⟨fun _ => z 0, fun _ => z 0, z 0, z 0⟩)],
  [], [], [o3 Y], [φ3 Y]⟩
theorem thf (Y) (Hon : ℕ → Prop) (h : Hon (Y 0) ∧ Hon (Y 1)) : (W3 Y).Thf Hon :=
  ⟨_, .head _, _, .head _, rfl, _, .head _, 0, ⟨two_pos, 0, by decide, .inl rfl⟩, fun S a => lt_of_le_of_lt (Finset.card_le_card (t := {2}) fun p m => by
    obtain ⟨l, x | ⟨_, x, _⟩⟩ := a p m
    · have : p < 3 := l
      interval_cases p
      exacts [absurd ⟨rfl, h.1⟩ x, absurd ⟨rfl, h.2⟩ x, by simp]
    · cases x) (by show _ < 2; decide)⟩
/-- Witness: 2 of 3, seeds 0 and 1 unrevealed. -/
theorem guess_met : OnName (P := P) (Fin.val : Fin 3 → ℕ) 2 (φ3 id) ∧ (W3 id).Thf fun y => ∃ s ∈ ({0, 1} : Finset (Fin 3)), y = s.val :=
  ⟨⟨rfl, rfl, fun _ _ _ _ _ _ _ a b => a.trans b.symm⟩, thf _ _ ⟨⟨0, by simp, rfl⟩, 1, by simp, rfl⟩⟩
/-- Mutant: one seed at two seats. Theft holds against one unrevealed seed, and there are not two. -/
theorem guess_needs_apart : ((W3 (· / 2)).Thf fun y => ∃ s ∈ ({0} : Finset (Fin 3)), y = s.val) ∧
    ¬ ∃ I ∈ Finset.powersetCard (3 - (2 - 1)) (Finset.univ : Finset (Fin 3)), I ⊆ {0} :=
  ⟨thf _ _ ⟨⟨0, by simp, rfl⟩, 0, by simp, rfl⟩, by decide⟩
/-- Mutant: N - t + 2 seeds. Theft holds against two unrevealed seeds, and there are not three. -/
theorem guess_exact : ((W3 id).Thf fun y => ∃ s ∈ ({0, 1} : Finset (Fin 3)), y = s.val) ∧
    ¬ ∃ I ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)), I ⊆ {0, 1} := ⟨guess_met.2, by decide⟩
/-! sweep: 2 of 3, for any word of the change -/
def Bq : Br P := ⟨0, 2, 1, fun _ _ _ => 1, (· = []), fun _ => True, fun _ => by simp, fun _ => one_pos, fun _ _ _ => one_pos, fun _ _ _ => le_rfl,
  fun _ h => h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
def V2 : View P := ⟨2, [], V.ms, [], [o0], [φ]⟩
theorem sweep_shared (ow0 : Tm) : SweepHyp Bq V2 (fun y => y = 10 ∨ y = 14) (fun _ => True) (fun _ => True)
    {r with ow := fun i => if i = 0 then ow0 else z 0} [o0] [2, 0] 2 1 o0.calls :=
  ⟨⟨⟨.nil, by simp [V2, View.ch], by simp [V2, View.ch], .nil, by decide, by decide, by decide⟩,
    ⟨.nil, by simp [V2, View.ch]⟩, by simp [V2], by simp [V2]⟩, by simp [View.Dev, V2, View.ch], ⟨fun _ => id, .head _⟩,
    List.forall_mem_singleton.mpr ⟨rfl, by simp [o0, Opening.Rng], trivial, ⟨0, ⟨1, by decide, rfl, .head _⟩, by simp [V2, View.ch, F, slots]⟩, 0, 1, by decide, rfl, .head _⟩,
    by simp, nc o0.calls, List.forall_mem_singleton.mpr (List.Subset.refl _), by decide, by (try dsimp only); decide,
    fun S a => lt_of_le_of_lt (Finset.card_le_card (t := {1}) fun p m => by
      obtain ⟨l, x⟩ := a p m
      have : p < 3 := l
      interval_cases p
      exacts [absurd ⟨rfl, .inl rfl⟩ x, by simp, absurd ⟨rfl, .inr rfl⟩ x]) (by (try dsimp only); decide),
    by (try dsimp only); decide, by (try dsimp only); decide, ⟨le_rfl, one_le_two, by (try dsimp only); decide⟩, by (try dsimp only); decide, rfl, ⟨trivial, rfl⟩, rfl,
    by (try dsimp only); decide, by (try dsimp only); decide, ⟨rfl, trivial⟩, ⟨2, rfl, by (try dsimp only); decide⟩, by (try dsimp only); decide, by (try dsimp only); decide⟩
/-- Mutant: n = 2t - 2 leaves R = t above V1's range. -/
example : ¬ max 2 (min (groups 2) 2) ≤ min (groups 2) 16 := by decide
end WitnessLedger.Toy
namespace TxidRuns
/-- Run with the date (a) and the test in the block (b) optional. -/
inductive Run' (a b : Bool) : List (Tx ℕ) → List (Id ℕ) → List (Id ℕ) → Prop
  | nil : Run' a b [] [] []
  | cons {l U M} (x : Tx ℕ) (m) : Run' a b l U M → m = x.made.map (fun i => (i.1, i.2.1, bif a then i.2.2 else 0)) → (∀ i ∈ x.ins, i ∈ U) → (∀ i ∈ m, i ∉ U) →
      (b → ∀ i ∈ x.made, ∀ y ∈ l, y.h = x.h → i ∉ y.made) → Run' a b (x :: l) (m ++ U.filter (· ∉ x.ins)) (m ++ M)
theorem no_date : ∃ l U M, Run' false true l U M ∧ ¬ M.Nodup :=
  ⟨_, _, _, .cons ⟨3, 7, [], 1⟩ _ (.cons ⟨2, 8, [(7, 0, 0)], 1⟩ _ (.cons ⟨1, 7, [], 1⟩ _ .nil rfl nofun nofun (by decide)) rfl (by decide) (by decide) (by decide))
    rfl nofun (by decide) (by decide), by decide⟩
theorem no_block_test : ∃ l U M, Run' true false l U M ∧ ¬ M.Nodup :=
  ⟨_, _, _, .cons ⟨1, 7, [], 1⟩ _ (.cons ⟨1, 8, [(7, 0, 1)], 1⟩ _ (.cons ⟨1, 7, [], 1⟩ _ .nil rfl nofun nofun nofun) rfl (by decide) (by decide) nofun)
    rfl nofun (by decide) nofun, by decide⟩
/-- Hypotheses pos and one are needed. -/
theorem needs_pos : ∃ l U, Run (D := ℕ) l U ∧ ¬ (l.flatMap (·.made)).Nodup ∧ ∀ x ∈ l, ∀ y ∈ l, x.ins ≠ [] → y.ins ≠ [] → x.txid = y.txid → x.ins = y.ins :=
  ⟨_, _, .cons ⟨1, 7, [(7, 0, 0)], 1⟩ (.cons ⟨0, 7, [], 1⟩ .nil .nil nofun nofun) (by decide) (by decide) (by decide), by decide, by decide⟩
theorem needs_one : ∃ l U, Run (D := ℕ) l U ∧ ¬ (l.flatMap (·.made)).Nodup ∧ ∀ x ∈ l, 0 < x.h :=
  ⟨_, _, .cons ⟨3, 8, [(7, 1, 1)], 1⟩ (.cons ⟨2, 8, [(7, 0, 1)], 1⟩ (.cons ⟨1, 7, [], 2⟩ .nil .nil nofun nofun) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide), by decide, by decide⟩
end TxidRuns
namespace WitnessLedger.MetInstances
open Par Toy Toy.Tm
/-- backed, with two live notes. -/
theorem backed_met : Led (P := Q) (fun t => if t = 0 then 20 else 0) V0.len V0.ch V0.ms [] ∧ [note 0, note 1].Nodup ∧
    (∀ o ∈ [note 0, note 1], Live V0.len V0.ch V0.ms o) ∧ ¬ V0.Sup [note 0, note 1] :=
  ⟨Led.block (P := Q) (sub := fun t => if t = 0 then 20 else 0) (b := []) [] [] 0 (Led.block (P := Q) (sub := fun t => if t = 0 then 20 else 0) (b := []) [((note 0).ow, ((), 10)), ((note 1).ow, ((), 10))] [] 0
    .zero (.nil _) (.refl _) le_rfl) (.nil _) (.refl _) le_rfl, by simp [note],
    fun o m => ⟨0, ⟨1, by decide, rfl, born0 o m⟩, by simp [V0, View.ch, F, slots]⟩, fun h => absurd h.2.2 (by decide +kernel)⟩
/-- Pool.tr: a coinbase's coin of 10 is taken by a bundle, which makes one of 6 and deposits 4. An id n parses to txid n / 4 and date n % 4. -/
def dec (n : ℕ) : TxidRuns.Id ℕ := (n / 4, 0, n % 4)
def deposit : Q.Form := ⟨⟨0, 2, 1, -4, [29], [], [], []⟩, 0, 1, z 0, 0, 0, []⟩
theorem pool_met : dec.Injective ∧ (∃ l, Pool (P := Q) dec (fun _ => 10) 2 [⟨1, deposit⟩] [] l [(4 * Q.tid deposit.sd, 6)]) ∧
    TapeTheorems.NoColl (fun c => Q.bits (Q.h c)) [Q.txc deposit.sd, .fr deposit.sd.rest] :=
  ⟨fun a b e => by simp only [dec, Prod.mk.injEq] at e; omega,
    ⟨_, Pool.block (P := Q) (dec := dec) (sub := fun _ => 10) (t := 1) (ch := []) (ms := []) (b := [deposit]) [] 8 [] 0
      (Pool.block (P := Q) (dec := dec) (sub := fun _ => 10) (t := 0) (ch := []) (ms := []) (b := []) [] 7 [(29, 10)] 0 .zero (.nil _ _) ⟨.nil, nofun, rfl, nofun⟩ le_rfl)
      (.cons [(4 * Q.tid deposit.sd, 6)] ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩ (by decide) (.nil _ _))
      ⟨.nil, nofun, rfl, nofun⟩ (Nat.zero_le _)⟩,
    free_ok (g := fun t => Q.bits (z (num t))) (fun _ _ e => e) (by decide +kernel)⟩
/-- founded without distinct seats: two honest members on one seed share a seat. -/
abbrev Fs : Fnd Q := {Fd with Y := fun _ _ => 2}
def Xs : Fs.R := ⟨(), 2, [Fs.line 0 (), (z 5, ()), (z 6, ())]⟩
theorem shared_seat : Fs.test Xs ∧ (∀ m, Xs.lines.set 0 (Fs.line m ()) = Xs.lines) ∧ ¬ Fs.Good Xs :=
  ⟨by show List.Nodup _; decide +kernel, fun _ => rfl, fun g => by
    obtain ⟨pl, own, inj⟩ := g.own
    have : ∀ p, Xs.lines[p]? = some (Fs.line 0 ()) → p = 0 := fun p h => by
      have l : p < 3 := (List.getElem?_eq_some_iff.mp h).1
      revert h; revert p; decide +kernel
    exact absurd (inj 0 1 (by decide) (by decide) ((this _ (own 0 (by decide))).trans (this _ (own 1 (by decide))).symm)) (by decide)⟩
end WitnessLedger.MetInstances
namespace WitnessLedger.Par.Wal
variable {W : Type} {P : Par W} (Z : Wal P) (par kd vr)
/-- The premises of finds and findsM hold for any h, wallet and passing request with two outputs: write output 1 from an address, and mine it. -/
theorem finds_met (r : P.Req) (ok : r.Ok) (n : r.n = 2) (e0 : P.Ent) (lb ct txt) (Y : P.Yt) (s : ℕ → P.K) : ∃ (V : View P) (x z : _), ¬ V.Dev ∧ x ∈ V.ch ∧ z ∈ V.lg ∧
    P.tid x.f.sd = P.tid z.2.sd ∧ z.2.Ok ∧ 1 < z.2.n ∧ Z.Paid par kd vr z.2 1 lb ct (Z.dec par (Z.key par vr (Z.adr par vr lb).2.2.2).1 ct) txt := by
  let ψ := P.al r.as (1 / 2); let a := Z.adr par vr lb; let ek := (Z.key par vr a.2.2.2).2; let pk := P.pk kd a.1 a.2.1
  let s' := Z.dec par (Z.key par vr a.2.2.2).1 ct
  let t := Z.ss par s' a.2.2.1 ct ek pk lb; let e := Z.enc par (Z.m1 t ψ 1 (Z.vt (r.v 1, txt)), ct, Z.m2 par s' ek ψ 1 (Z.lz lb))
  let q : P.Req := {r with parts := [e0, e], ow := fun i => if i = 1 then P.h (.ow (Z.ch t ψ (P.lam e) 1) pk) else r.ow i}
  refine ⟨⟨1, [(⟨0, q.form s 0 0⟩, q.ports s 0)], [], [(Y, q)], [], []⟩, _, _, ?_, .head _, .head _, rfl,
    {ok with off := ⟨ok.off.1, (if_neg (by show r.n ≠ 1; omega)).trans ok.off.2⟩}, by show 1 < r.n; omega, rfl, rfl⟩
  rintro ⟨x, hx, y, hy, -, h⟩
  obtain rfl := List.mem_singleton.mp hx
  obtain rfl := List.mem_singleton.mp hy
  simp [Req.form] at h
/-- The premise of sweep_back holds for any h, wallet and sweep, once the host has written the change and part 0. -/
theorem kept_met (r : P.Req) (os : List P.Opening) (ps iv sr) : ∃ ow0 e0, Z.Kept par r.file.kd vr
    (Req.sweep {r with ow := fun i => if i = 0 then ow0 else r.ow i, parts := e0 :: r.parts.tail} os ps) iv sr :=
  let w := (os.map (·.v)).sum
  let ow0 := P.h (.ow (Z.ch0 (Z.ok par vr) (Z.eta iv w sr)) (P.pk r.file.kd (Z.chg par vr iv).1 (Z.chg par vr iv).2))
  let ψ := P.al (Req.sweep {r with ow := fun i => if i = 0 then ow0 else r.ow i} os ps).as 0
  ⟨ow0, Z.enc0 par (Z.m3 par vr iv sr, Z.m4 (Z.ok par vr) ψ iv (Z.wz w), iv), rfl, rfl⟩
end WitnessLedger.Par.Wal
#print axioms WitnessLedger.Toy.guess_met
#print axioms WitnessLedger.Toy.sweep_shared
#print axioms WitnessLedger.MetInstances.backed_met
#print axioms WitnessLedger.MetInstances.pool_met
#print axioms WitnessLedger.Par.Wal.finds_met
#print axioms WitnessLedger.Par.Wal.kept_met
