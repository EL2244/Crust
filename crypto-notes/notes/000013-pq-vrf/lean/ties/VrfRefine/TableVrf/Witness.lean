import VrfRefine.TableVrf.Main
import VrfRefine.TableVrfHash.Main
/-! # The premises can be met, honest runs are accepted, and altered verifiers fail the claims -/
noncomputable section
namespace VrfRefine.TableVrf.Witness
open Classical Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash
open Common (Bytes)

/-! ## Outside calls for each hash -/
theorem words_onto (n : Usize) (b : Bytes) (h : b.length = 4 * n.val) : ∃ a : Words n, spell a.val = b := by
  have (k : ℕ) : ∀ b : Bytes, b.length = 4 * k → ∃ l : List U32, l.length = k ∧ spell l = b := by
    induction k with
    | zero => exact fun b h => ⟨[], rfl, (List.length_eq_zero_iff.1 h).symm⟩
    | succ k ih =>
      intro b h
      obtain ⟨l, h1, h2⟩ := ih (b.drop 4) (by simp; omega)
      refine ⟨core.num.U32.from_be_bytes (.from (unbytes (b.take 4)) (by simp; omega)) :: l, by simp [h1], ?_⟩
      rw [spell_cons, from_be, h2]; simp
  obtain ⟨l, h1, h2⟩ := this n.val b h
  exact ⟨.from l h1, by simpa using h2⟩
theorem full_onto : Function.Surjective full := fun y =>
  let ⟨a, h⟩ := words_onto 8#usize (.ofFn y) (by simp); ⟨a, by rw [full, h, fix_ofFn]⟩
theorem half_onto : Function.Surjective half := fun y =>
  let ⟨a, h⟩ := words_onto 4#usize (.ofFn y) (by simp); ⟨a, by rw [half, h, fix_ofFn]⟩
theorem lanes_onto {n : Usize} (f : ℕ → Words n) : ∃ a : Wide n, ∀ i < 16, lane a i = f i :=
  ⟨.from ((List.range n.val).map fun j => .from ((List.range 16).map fun i => (f i).val[j]!) (by simp)) (by simp), fun i hi =>
    array_ext fun j hj => by rw [lane_get _ _ hj, getElem!_pos _ j (by simpa using hj), getElem!_pos _ i (by simpa using hi)]; simp⟩
def one (y : Node) : Result (Words 8#usize) := ok (full_onto y).choose
def short (y : Half) : Result (Words 4#usize) := ok (half_onto y).choose
def many (y : ℕ → Node) : Result (Wide 8#usize) := ok (lanes_onto fun i => (full_onto (y i)).choose).choose
def shorts (y : ℕ → Half) : Result (Wide 4#usize) := ok (lanes_onto fun i => (half_onto (y i)).choose).choose
theorem one_spec (y) : one y ⦃ a => full a = y ⦄ := WP.spec_ok _ |>.2 (full_onto y).choose_spec
theorem short_spec (y) : short y ⦃ a => half a = y ⦄ := WP.spec_ok _ |>.2 (half_onto y).choose_spec
theorem many_spec (y) : many y ⦃ a => ∀ i < 16, full (lane a i) = y i ⦄ := WP.spec_ok _ |>.2 fun i hi => by
  rw [(lanes_onto _).choose_spec i hi, (full_onto _).choose_spec]
theorem shorts_spec (y) : shorts y ⦃ a => ∀ i < 16, half (lane a i) = y i ⦄ := WP.spec_ok _ |>.2 fun i hi => by
  rw [(lanes_onto _).choose_spec i hi, (half_onto _).choose_spec]
def pair (a b : Words 8#usize) : Words 16#usize := .from (a.val ++ b.val) (by simp)
theorem pair_inj {a b c d} (h : pair a b = pair c d) : a = c ∧ b = d :=
  have := List.append_inj (s₁ := a.val) (t₁ := b.val) (s₂ := c.val) (t₂ := d.val) (by simpa [pair] using congrArg (·.val) h) (by simp)
  ⟨Aeneas.Std.Array.ext _ _ this.1, Aeneas.Std.Array.ext _ _ this.2⟩
/-- The hasher's state has room for the inputs of draws. -/
def keep (u : Words 8#usize × Words 8#usize × U32 × U32 × Words 8#usize) : sha256.Sha256 U32 :=
  ⟨u.1, pair u.2.1 u.2.2.2.2, ⟨u.2.2.1.bv ++ u.2.2.2.1.bv⟩⟩
def keepWide (u : Words 8#usize × Words 8#usize × U32 × node.Lanes × Wide 8#usize) : sha256.Sha256 node.Lanes :=
  ⟨u.2.2.2.2, .from (pair u.1 u.2.1 :: List.replicate 15 u.2.2.2.1) rfl, ⟨u.2.2.1.bv ++ u.2.2.1.bv⟩⟩
theorem halves {a b c d : U32} (h : (⟨a.bv ++ b.bv⟩ : U64) = ⟨c.bv ++ d.bv⟩) : a = c ∧ b = d :=
  have (a b c d : BitVec 32) (h : a ++ b = c ++ d) : a = c ∧ b = d := by
    have h := congrArg BitVec.toNat h
    have hb := b.isLt; have hd := d.isLt
    rw [BitVec.toNat_append, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt hb, ← Nat.shiftLeft_add_eq_or_of_lt hd,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq] at h
    exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩
  (this _ _ _ _ (UScalar.mk.inj h)).imp Scalar.ueq Scalar.ueq
theorem keep_inj : Function.Injective keep := fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by
  obtain ⟨rfl, h2, h3⟩ := sha256.Sha256.mk.inj h
  obtain ⟨rfl, rfl⟩ := pair_inj h2
  obtain ⟨rfl, rfl⟩ := halves h3
  rfl
theorem keepWide_inj : Function.Injective keepWide := fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by
  obtain ⟨rfl, h2, h3⟩ := sha256.Sha256.mk.inj h
  have h2 := congrArg (·.val) h2
  simp only [Array.from_val, List.replicate_succ (n := 14), List.cons.injEq] at h2
  obtain ⟨rfl, rfl⟩ := pair_inj h2.1
  obtain rfl := h2.2.1
  obtain ⟨rfl, -⟩ := halves h3
  rfl
@[reducible] def ideal (g : Bytes → Node) : Ext where
  hash_parent l r := one (onChains g (.parent (full l) (full r)))
  hash_step x := one (onChains g (.step (full x)))
  hash_chain_end_lanes s c := many fun i => onChains g (.secret (full s) (index c.val[i]!))
  hash_step_lanes x := many fun i => onChains g (.step (full (lane x i)))
  hash_chain_end s c := one (onChains g (.secret (full s) (index c)))
  hash_chain_output r c j x m := one (onChains g (.output (full r) (index c) (index j) (full x) (bytes m.val)))
  hash_salt s := short (cut 16 (onChains g (.salt (full s))))
  hash_table_secret s c := short (cut 16 (onChains g (.secret (full s) (index c))))
  hash_table_secret_lanes s c := shorts fun i => cut 16 (onChains g (.secret (full s) (index c.val[i]!)))
  hash_leaf t c x := one (onChains g (.leaf (half t) (index c) (half x)))
  hash_leaf_lanes t c x := many fun i => onChains g (.leaf (half t) (index c.val[i]!) (half (lane x i)))
  hash_parent_lanes l r := many fun i => onChains g (.parent (full (lane l i)) (full (lane r i)))
  hash_table_output t r c x m := one (onTable g (.output (Fin.append (half t) (full r)) (index c) (ix 1) (half x) (bytes m.val)))
  hash_draws r a c j x := ok (keep (r, a, c, j, x))
  hash_draws_lanes r a c j x := ok (keepWide (r, a, c, j, x))
  hash_gap_draw d e b := let u := keep.invFun d; one (draw g u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 false e b)
  hash_gap_draw_lanes d e b := let u := keepWide.invFun d
    many fun i => draw g u.1 u.2.1 u.2.2.1 u.2.2.2.1.val[i]! (lane u.2.2.2.2 i) false e.val[i]! (lane b i)
  hash_value_draw d e b := let u := keep.invFun d; one (draw g u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 true e b)
/-- Computes is met for every hash. -/
theorem met (g : Bytes → Node) : Computes g (ideal g) := by
  refine ⟨fun _ => short_spec _, fun _ _ => one_spec _, fun _ _ => many_spec _, fun _ _ => short_spec _, fun _ _ => shorts_spec _,
    fun _ => one_spec _, fun _ => many_spec _, fun _ _ _ => one_spec _, fun _ _ _ => many_spec _, fun _ _ => one_spec _,
    fun _ _ => many_spec _, fun _ _ _ _ _ => one_spec _, fun _ _ _ _ _ => one_spec _,
    fun r a c j x => WP.spec_ok _ |>.2 fun e b => ?_, fun r a c j x => WP.spec_ok _ |>.2 fun e b => ?_⟩
  · have u := Function.leftInverse_invFun keep_inj (r, a, c, j, x)
    exact ⟨WP.spec_mono (one_spec _) fun _ h => h.trans (by rw [u]), WP.spec_mono (one_spec _) fun _ h => h.trans (by rw [u])⟩
  · have u := Function.leftInverse_invFun keepWide_inj (r, a, c, j, x)
    exact WP.spec_mono (many_spec _) fun _ h i hi => (h i hi).trans (by rw [u])
theorem named_inj {K S : Type} : Function.Injective (named (K := K) (S := S)) := by
  rintro (_ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _) h <;> simp only [named, reduceCtorEq] at h <;> try cases h <;> try rfl
  obtain ⟨rfl, rfl, rfl, rfl, u⟩ := Point.output.inj h
  rw [(Slice.eq_iff _ _).2 (bytes_injective u)]
/-- The maps from points to strings exist, and messages are a finite type, as the bounds on bias ask. -/
theorem spells : (∀ a b, ∃ e : Point (Str a) (Str b) (Slice U8) ↪ Bytes, Spells e) ∧
    (∃ e : Point Node Node Lottery.Draw ↪ Bytes, ∀ p, e p = Lottery.bytes p) ∧ Finite (Slice U8) :=
  ⟨fun a b => ⟨⟨fun p => (named p).bytes, fun _ _ h => named_inj ((separated a b _ _).1 h)⟩, fun _ => rfl⟩,
   ⟨⟨_, Lottery.encoded⟩, fun _ => rfl⟩, by
    have : Finite (Fin 256) := inferInstance
    exact (Set.finite_coe_iff.2 (List.finite_length_le (Fin 256) Usize.max)).of_injective
      (fun s : Slice U8 => ⟨bytes s.val, by simp⟩) fun a b h => (Slice.eq_iff _ _).2 (bytes_injective (Subtype.mk.inj h))⟩
/-- Beacons that agree with β, and cover a slot, can be handed over. -/
theorem supplied (β) {t T} (h : Lottery.IsTerms t T) (c : Fin T.slots) : ∃ B, Lottery.Agrees B β ∧ Lottery.Covers B T c := by
  have := Nat.div_le_div_right (c := T.epoch) (Nat.div_mul_le_self c T.window)
  have := Nat.div_le_self c T.epoch
  have : c.val < 2 ^ 20 := h.1 ▸ c.2
  exact ⟨_, Lottery.agrees_supply (c / T.epoch + 1), Lottery.holds_supply.2 (by omega), Lottery.holds_supply.2 (by omega)⟩

/-! ## Honest runs -/
open TableVrfHash in
/-- On the crate's own SHA-256, honest proofs verify, and an honest ticket does unless points that the seed fixes collide. -/
theorem honest :
    (∀ e, Spells e → Sound (Table.code e crate) sha) ∧ (∀ e l, Spells e → Sound (Chain.code e l crate) sha) ∧
    ∀ t T, Lottery.IsTerms t T → ∀ s, Lottery.Clash (onDraws sha) (T.audit (noted (onDraws sha)) s).2 ∨ ∀ a β c ρ y π,
      Lottery.claimOf crate t T s a β c ρ = some (y, π) → Lottery.verifyOf crate t T (Lottery.keyOf crate t s a) a β c ρ π = some y :=
  ⟨fun e he => ((Main.table_plays e he).1 _ _ joins.2).2.1, fun e l he => ((Main.chain_plays e l he).1 _ _ joins.2).2.1,
   fun t T h s => (Lottery.correct T _ s).imp_right fun u a β c ρ y π v => by
    have r := Main.lottery_runs _ _ joins.2 t T h a β c
    rw [r.1, (r.2 s).1]; exact u a β c ρ y π (((r.2 s).2.1 ρ).symm.trans v)⟩
/-- One slot in a window and an epoch, on one chain. -/
def tiny : Lottery.Terms := Lottery.row 1 1 1 0
def tinyCode : lottery.terms.Terms := ⟨⟨1#u32, 1#u32, 1#u32, 1#u32⟩, ⟨1#u32, 1000#u32⟩⟩
theorem tiny_is : Lottery.IsTerms tinyCode tiny := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
def top : Node := fun _ => 255
/-- Under the hash whose bytes are all 255 the first slot is a candidate, which wins at the cap and loses at the rate zero. -/
theorem tiny_verify (a β) (ρ : Lottery.Rate) (h : tiny.allows ρ) : tiny.verify (M := Id) (onDraws fun _ => top) top a β ⟨0, by decide⟩ ρ (top, []) =
    if tiny.admits ρ top then some top else none := by
  have gap : tiny.gapQuick top = 0 := by decide +kernel
  have replay : tiny.replay (M := Id) (fun _ => tiny.gapQuick top) 0 0 (tiny.start 0) = true := by
    rw [Lottery.Terms.replay, gap]; rfl
  unfold Lottery.Terms.verify
  exact (if_pos ⟨h, rfl⟩).trans ((if_pos replay).trans rfl)

/-! ## Altered verifiers -/
theorem climb_const {z : Node} (l c x) {p : List Node} (h : p ≠ []) : climbI (fun _ _ _ _ => z) l c x p = z := by
  induction p generalizing l c x with
  | nil => exact absurd rfl h
  | cons s p ih => rw [climbI_cons, ite_self]; cases p; exacts [rfl, ih _ _ _ (by simp)]
def zero : Words 8#usize := .repeat 8#usize 0#u32
def path (n : ℕ) (h : n ≤ 20 := by decide) : Row := .from (List.replicate n zero) (by have := usize_big; simp; omega)
def nothing : Slice U8 := .from [] (by simp)
/-- A verifier of tables that does not climb the path. -/
theorem table_must_climb : ¬ ∀ g (X : Ext), Computes g X → ∀ (k : table.PublicKey) (c : U32) (h : c.val < 2 ^ 20) m (p : table.Proof),
    p.path.val.length = 20 → (k.output c p.secret m >>= fun y => ok (.Ok y)) ⦃ r =>
      Verdict r (Table.verify (M := Id) (onTable g) 20 (Table.pub k) ⟨c.val, h⟩ (bytes m.val) (Table.proof p)) ⦄ := fun all => by
  obtain ⟨r, hr⟩ := full_onto top
  have := all (fun _ => 0) _ (met _) ⟨.repeat 4#usize 0#u32, r⟩ 0#u32 (by decide) nothing ⟨.repeat 4#usize 0#u32, path 20⟩ (by simp [path])
  rw [Table.verify_if, if_neg fun u => absurd ((climb_const (z := 0) _ _ _ (by simp [Table.proof, path])).symm.trans
    (u.2.trans ((Table.root_append ..).trans hr))) (by decide)] at this
  obtain ⟨y, e, -⟩ := WP.spec_imp_exists ((met fun _ => 0).tableOutput (.repeat 4#usize 0#u32) r 0#u32 (.repeat 4#usize 0#u32) nothing)
  simp [table.PublicKey.output, hash.table_output, e, Verdict] at this
/-- A verifier of chain trees that reads the slot under the other layout. -/
theorem chain_must_place : ¬ ∀ g (X : Ext), Computes g X → ∀ (k : chain_tree.PublicKey) (c : U32) (h : c.val < 2 ^ 20) m
    (p : chains.Opening), k.layout = .Consecutive → p.path.val.length = 10 →
      chain_tree.PublicKey.verify { k with layout := .Interleaved } c m p ⦃ r => Verdict r (ChainTree.verify (M := Id) (onChains g)
        Chain.shape (full k.root) (Chain.place k.layout ⟨c.val, h⟩) (bytes m.val) (Chain.proof p)) ⦄ := fun all => by
  let g (b : Bytes) : Node := if b[3]! = 6 then fun _ => b[39]! else 0
  obtain ⟨r, hr⟩ := full_onto 0
  have val (q : Chain.shape.Pos) : ChainTree.verify (M := Id) (onChains g) Chain.shape (full r) q (bytes nothing.val)
      (Chain.proof ⟨zero, path 10⟩) = some fun _ => (be 4 (ix q.1))[3]! := by
    rw [Chain.verify_if, if_pos ⟨by simp [Chain.proof, path, Chain.shape],
      (climb_const (z := 0) _ _ _ (by simp [Chain.proof, path])).trans hr.symm⟩, hr]
    rfl
  obtain ⟨v, e, h⟩ := WP.spec_imp_exists (all g _ (met g) ⟨r, .Consecutive⟩ 1#u32 (by decide) nothing ⟨zero, path 10⟩ rfl (by simp [path]))
  have h' := Chain.judges g _ (met g) ⟨r, .Interleaved⟩ 1#u32 (by decide) nothing ⟨zero, path 10⟩ (by simp [path])
  rw [e, WP.spec_ok, val] at h'
  rw [val] at h
  obtain ⟨u, rfl, h⟩ := h
  obtain ⟨u', e', h'⟩ := h'
  cases e'
  exact absurd (congrFun (h.symm.trans h') 0) (show ¬ (be 4 (ix 0))[3]! = (be 4 (ix 1))[3]! by decide)
/-- A verifier of tickets that takes the cap for the rate. It accepts the honest ticket of tiny_verify at the rate zero. -/
theorem lottery_must_rate : ¬ ∀ g (X : Ext), Computes g X → ∀ (k : lottery.verifier.PublicKey) T r ρ B β, Lottery.IsTerms k.terms T →
    Lottery.IsRate r ρ → Lottery.Agrees B β → ∀ (c : U32) (h : c.val < T.slots) p, k.verify c k.terms.cap B p ⦃ v => ∀ y,
      (∃ u, v = .Ok u ∧ full u = y) ↔ Lottery.Covers B T c.val ∧ T.verify (M := Id) (onDraws g) (full k.root) (fixed 32 k.account.val) β
        ⟨c.val, h⟩ ρ (Chain.proof p) = some y ⦄ := fun all => by
  obtain ⟨r, hr⟩ := full_onto top
  let k : lottery.verifier.PublicKey := ⟨r, tinyCode, .repeat 32#usize 0#u8⟩
  have π : Chain.proof ⟨r, path 0⟩ = (top, []) := by simp [Chain.proof, path, hr]
  obtain ⟨v, e, h⟩ := WP.spec_imp_exists (all (fun _ => top) _ (met _) k tiny _ ⟨0, 1, by decide⟩ _ (fun _ => 0) tiny_is
    (Lottery.isRate _) (Lottery.agrees_supply 1) 0#u32 (by decide) ⟨r, path 0⟩)
  have h' := Main.lottery_verifies.2.1 (fun _ => top) _ (met _) k tiny _ tiny.cap _ (fun _ => 0) tiny_is tiny_is.2.2.2.2.2
    (Lottery.agrees_supply 1) 0#u32 (by decide) ⟨r, path 0⟩
  rw [e, WP.spec_ok] at h'
  have := (h top).1 ((h' top).2 ⟨⟨Lottery.holds_supply.2 (by decide), Lottery.holds_supply.2 (by decide)⟩, by
    rw [π, show full k.root = top from hr]; exact (tiny_verify _ _ _ (by decide)).trans (if_pos (by decide +kernel))⟩)
  rw [π, show full k.root = top from hr] at this
  exact absurd (this.2.symm.trans ((tiny_verify _ _ _ (by decide)).trans (if_neg (by decide +kernel)))) (by simp)
end VrfRefine.TableVrf.Witness
