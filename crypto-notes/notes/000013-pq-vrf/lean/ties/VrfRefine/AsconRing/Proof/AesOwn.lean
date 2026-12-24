import VrfRefine.AsconRing.Proof.AesPerm
import VrfRefine.AsconRing.Proof.AesFits
import VrfRefine.AsconRing.Witness
import VrfRefine.AsconRingHash.Main
/-! # The crate's own hashes and ciphers -/
noncomputable section
namespace VrfRefine.AsconRing
open Classical Vrf.Ring Vrf.Ring.Code Common Fips204.Keccak
open Vrf.Math hiding val
open VrfRefine.AsconRingHash hiding tables
open Vrf.Vole (val val_via val_map val_each val_bind val_all val_pure)
theorem sum_bit {w n : ℕ} (y : Fin n → BitVec w) (k : Fin n) {b} (h : b < w) :
    (∑ i, (y i).toNat <<< (w * i.val)).testBit (w * k + b) = (y k).toNat.testBit b := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    have e : ∑ i, (y i).toNat <<< (w * i.val) = 2 ^ w * (∑ i : Fin n, (y i.succ).toNat <<< (w * i.val)) + (y 0).toNat := by
      simp only [Fin.sum_univ_succ, Finset.mul_sum, Nat.shiftLeft_eq, Fin.val_succ, Fin.val_zero, mul_zero, pow_zero, mul_one]
      rw [add_comm]
      exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => by ring)
    rw [e, Nat.testBit_two_pow_mul_add _ (y 0).isLt]
    cases k using Fin.cases with
    | zero => simp [h]
    | succ k => rw [Fin.val_succ, mul_add, mul_one, if_neg (by omega), show w * k + w + b - w = w * k + b by omega, ih]
theorem joined_bit {n : ℕ} (y : Fin n → BitVec 128) {b} (h : b < 128 * n) :
    (joined y).testBit b = (y ⟨b / 128, by omega⟩).toNat.testBit (b % 128) := by
  rw [← sum_bit y _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]; rfl
theorem counter_bit (E x) {n b} (h : b < 8 * n) : (lead (counter E x) n).testBit b = (E (x ^^^ .ofNat 128 (b / 128))).toNat.testBit (b % 128) := by
  rw [lead_bit _ h, sb, counter, show b / 8 / 16 = b / 128 by omega, Fin.val_ofNat, show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, show 8 * (b / 8 % 16) + b % 8 = b % 128 by omega, decide_eq_true (by omega)]
  rfl
theorem counter_word (E x) {n k} (h : 16 * (k + 1) ≤ n) : word (lead (counter E x) n) (128 * k) 128 = E (x ^^^ .ofNat 128 k) :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [word, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, counter_bit _ _ (by omega), show (128 * k + i) / 128 = k by omega,
      show (128 * k + i) % 128 = i by omega, decide_eq_true hi]
    rfl
theorem counter_joined (E x) {b} (h : b < 128 * 13) :
    (lead (counter E x) 208).testBit b = (joined fun i : Fin 13 => E (x ^^^ .ofNat 128 i)).testBit b := by
  rw [counter_bit _ _ h, joined_bit _ h]
attribute [local irreducible] lead counter Faest.aes joined
/-- G on the strings of the suite Aes, read at the strings of the suite Shake. -/
def moved (G : Bytes → Stream) (s : Bytes) : Stream := if h : ∃ x : Use × Use, x.1.string = s ∧ inAes x.1 = some x.2 then G h.choose.2.string else G s
theorem moved_at (G) {x y} (h : inAes x = some y) : moved G x.string = G y.string := by
  have e : ∃ z : Use × Use, z.1.string = x.string ∧ inAes z.1 = some z.2 := ⟨(x, y), rfl, h⟩
  have := e.choose_spec
  rw [moved, dif_pos e, Option.some.inj (this.2.symm.trans (string_inj this.1 ▸ h))]
theorem aes_apart (c c' : Σ b : Hash, Fin b.calls) (y) (h : (use c.1 c.2).bind inAes = some y) (h' : (use c'.1 c'.2).bind inAes = some y) :
    c = c' := by
  obtain ⟨x, a, b⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x', a', b'⟩ := Option.bind_eq_some_iff.1 h'
  have s {b j u d x m v r} (e : use b j = some (.statement u d x m v r)) : u = .Shake := by
    rcases b with (_ | _) | ⟨_ | _, _⟩ | ⟨_ | _ | _ | _ | _ | ⟨_, _ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
    case rest.node => simp only [use] at e; split at e <;> cases e
    all_goals cases e
    rfl
  refine use_inj c c' x a (a'.trans (congrArg _ ?_))
  cases x <;> cases b <;> cases x' <;> cases b'
  case statement.refl.statement.refl => rw [s a, s a']
  all_goals rfl
/-- The points that go to AES. -/
def Ciphered : Hash → Prop | .rest ⟨.node .., _⟩ | .rest ⟨.leaf .., _⟩ | .rest ⟨.one _, _⟩ | .rest ⟨.chi _, _⟩ => True | _ => False
theorem table_moved (G fill) {y : Hash} (h : ¬ Ciphered y) : table G .Aes fill y = table (moved G) .Shake fill y := by
  rcases y with (_ | _) | ⟨_ | _, _⟩ | ⟨_ | _ | _ | _ | _ | ⟨_, _ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  case rest.node | rest.leaf | rest.one | rest.chi => exact (h trivial).elim
  case inner.inl | inner.inr | outer.inl | outer.inr | rest.second | rest.third =>
    exact congrArg (fun f => word (lead f 32) 0 256) (moved_at G rfl).symm
  case rest.label.none => exact congrArg (fun f m => bit (lead f 8) (Code.mask m)) (moved_at G rfl).symm
  case rest.delta => exact congrArg (fun f => chal (lead f 24) 0) (moved_at G rfl).symm
  case rest.grind => exact congrArg (fun f => (word (lead f 24) 121 16).toFin) (moved_at G rfl).symm
  all_goals rfl
section
variable {S : Setup} {ℓ : S.Lanes} {X M : Type} {u : S.Outputs ℓ X M} (a : S.Aes X M) (t : (y : _) → Setup.Aes.Ans u y)
theorem val_leaf (σ i j s p) : val t (a.run u (.rest ⟨.leaf σ i j s, p⟩)) = a.cut i fun n => t (.inr (.inl (s, true, a.leaf σ ⟨i, j⟩ n))) :=
  (val_map ..).trans (congrArg _ (val_all ..))
theorem val_one (h p) : val t (a.run u (.rest ⟨.one h, p⟩)) = (fun r k => a.toK (t (.inr (.inr (h, true, a.line (r, k))))), ()) :=
  (val_map ..).trans (by rw [val_all]; rfl)
theorem val_chi (h p) : val t (a.run u (.rest ⟨.chi h, p⟩)) = fun k => a.toK (t (.inr (.inr (h, true, a.weight k)))) := by
  rw [Setup.Aes.run, val_all]; rfl
end
theorem run_hash {ω} {y : Hash} (h : ¬ Ciphered y) : aesRun ω y = up ((blocks ω).run y) := by
  rcases y with _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  case rest.node | rest.leaf | rest.one | rest.chi => exact (h trivial).elim
  all_goals rfl
theorem table_ciphered {ω} (G fill) (t : (y : _) → Setup.Aes.Ans ω y) (h₁ : ∀ k x, t (.inr (.inl (k, true, x))) = Faest.aes 128 k x)
    (h₂ : ∀ k x, t (.inr (.inr (k, true, x))) = Faest.aes 256 k x) {y : Hash} (c : Hit y) (h : Ciphered y) :
    table G .Aes fill y = val t (aesRun ω y) := by
  rcases y with _ | _ | ⟨_ | _ | _ | ⟨σ, p, s⟩ | ⟨σ, i, j, s⟩ | _ | _ | _ | _ | _ | d | _ | d | _ | _, _⟩
  case rest.node =>
    refine (dif_pos (c _ rfl)).trans (Prod.ext ((counter_word _ _ (k := 0) (by decide)).trans (h₁ ..).symm)
      ((counter_word _ _ (k := 1) (by decide)).trans (h₁ ..).symm))
  case rest.leaf =>
    rw [val_leaf, funext fun n => h₁ s (suite.leaf σ ⟨i, j⟩ n)]
    refine Prod.ext (BitVec.eq_of_getLsbD_eq fun b hb => ?_) (Prod.ext (funext fun w => ?_) (funext₂ fun m t => ?_))
    · refine (BitVec.getLsbD_ofNat ..).trans (Eq.trans ?_ (BitVec.getLsbD_ofNat ..).symm)
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
      exact congrArg _ (counter_joined _ _ (b := 0 + b) (by omega))
    · exact bit_inj.2 (counter_joined _ _ (by have := AsconRingHash.wire_lt w; omega))
    · exact bit_inj.2 (counter_joined _ _ (by have := AsconRingHash.mask_lt m; have : t.val < 11 := t.2; omega))
  case rest.one =>
    refine Eq.trans ?_ (val_one suite t ..).symm
    refine Prod.ext (funext₂ fun r k => congrArg (fun x => (⟨x⟩ : Gf 128)) (Eq.trans ?_ (h₂ ..).symm)) rfl
    exact counter_word (Faest.aes 256 d) (.ofNat 128 (12 <<< 56)) (n := 16 * 4812) (k := 1203 * r + column k) (by have := column_lt k; have : r.val < 4 := r.2; omega)
  case rest.chi =>
    refine Eq.trans ?_ (val_chi suite t ..).symm
    refine funext fun k => congrArg (fun x => (⟨x⟩ : Gf 128)) (Eq.trans ?_ (h₂ ..).symm)
    exact counter_word (Faest.aes 256 d) (.ofNat 128 (13 <<< 56)) (n := 16 * 2544) (k := check k) (by have := check_lt k; omega)
  all_goals exact h.elim
theorem aesOwn : AesOwn := by
  let π : Perms := (fun k => .ofBijective _ (Vrf.Transparency.Nets.aes_injective k).bijective_of_finite,
    fun k => .ofBijective _ (aes256_injective k).bijective_of_finite)
  refine ⟨π, fun _ _ => rfl, fun _ _ => rfl, aes_apart, ?_⟩
  choose U E _ _ _ _ s e h using AsconRingHash.cut
  let ω : setup.Outputs lanes In Bytes := ⟨U, E, s⟩
  let r (G : Bytes → Stream) (c : (blocks ω).Call) : (blocks ω).Ans c := if j : ∃ x, use c.1 c.2 = some x then
    e c.1 c.2 j.choose j.choose_spec fun i => sb (moved G j.choose.string) i else Classical.arbitrary _
  have hr (G b j x k) : r G ⟨b, j⟩ = e b j x k fun i => sb (moved G x.string) i := by
    have u : ∃ x, use b j = some x := ⟨x, k⟩
    have : ∀ y (k' : use b j = some y), e b j y k' (fun i => sb (moved G y.string) i) = e b j x k fun i => sb (moved G x.string) i :=
      fun y k' => by cases k.symm.trans k'; rfl
    exact (dif_pos u).trans (this _ _)
  let t (G : Bytes → Stream) : Tabs ω := fun
    | .inl (.inl (.inl a)) => block (lead (G (Use.point a).string) 40) 0 | .inl (.inl (.inr _)) => ()
    | .inl (.inr y) => r G y | .inr a => fun i : Fin 32 => G (Use.output a.1 a.2).string i
  have same (G) : ∃ fill, AsconRingHash.tables G .Aes fill = tablesOf (aesRun ω) (withPerms (t G, π)) := by
    let g (y) := withPerms (t G, π) (.inl (.inr y))
    let fill : (z : Point) → z.Ans := fun z => if h : ∀ τ, δ.ι.e τ ≠ z then val g (aesRun ω (.rest ⟨z, h⟩)) else Classical.arbitrary _
    refine ⟨fill, congrArg (Tables.mk _ · _) (funext fun z => congrArg (val · (δ.run z)) (funext fun y => ?_))⟩
    show _ = val g (aesRun ω y)
    by_cases c : Hit y
    · by_cases d : Ciphered y
      · exact table_ciphered G fill g (fun _ _ => rfl) (fun _ _ => rfl) c d
      · rw [table_moved G fill d, run_hash d, up, val_via]
        show _ = val (r G) _
        rw [Blocks.run, val_map, val_each]
        exact (read_model _ y).symm.trans (congrArg ((blocks ω).read y) (h _ (hit_home c) _ fill _ (hr G _)).symm)
    · obtain ⟨⟨z, hz⟩, rfl, k⟩ : ∃ z, y = .rest z ∧ ¬ Called z.1 := by simpa using c
      exact (separates.2.2 G .Aes fill z k).trans (dif_pos hz)
  refine ⟨ω, e, t, fun G => ⟨fun _ => rfl, fun b j x k y hy => (hr G b j x k).trans (congrArg (fun f => e b j x k fun i => sb f i) (moved_at G hy)), fun _ _ => rfl, same G⟩,
    fun o => if o = (t shake128, π) then crate else (computes_met .Aes (tablesOf (aesRun ω) (withPerms o))).choose, fun o => ?_, if_pos rfl⟩
  show Computes (if o = (t shake128, π) then crate else _) .Aes _
  split
  · rename_i j
    obtain ⟨fill, g⟩ := same shake128
    exact j ▸ g ▸ hashes_join.1 .Aes fill
  · exact (computes_met .Aes _).choose_spec
end VrfRefine.AsconRing
