import Vrf.Transparency.Proof.Bytes.Shapes
/-! # Theorem 1 for the system of all shapes -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Sound Rounds Function Nizk
open Fintype (card)
variable {cap : ℕ} {T T' : Tb cap} {h : ∀ long, Builds long} {D t : ℕ}

/-! ## What the first hash covers -/
def Covers (T : Tb cap) : Stmt → Stmt → Prop
  | .shard o e c r, st => c = 0 ∧ ∃ c v, T (.rows r) = some v ∧ st = .shard o e c (le 32 (v.val % 2 ^ 256))
  | a, st => st = a
theorem number_digest (v : ℕ) : number (le 32 (v % 2 ^ 256)) = v % 2 ^ 256 :=
  number_le ((Nat.mod_lt _ (by positivity)).trans_eq (pow_mul 2 8 32))
theorem Kind.covers {x a l} (k : Kind h D x a l) {st} (c : Can T (x.F.stmt x.s) st) : Covers T a st := by
  cases k with
  | key | labels => exact c.symm
  | shard =>
    obtain ⟨n, -, c⟩ := can_bind.1 c
    obtain ⟨_, a, c⟩ := can_bind.1 c
    obtain ⟨v, b, rfl⟩ := can_H.1 a
    exact ⟨rfl, n, v, b, c.symm⟩
theorem Kind.same (n : ¬ (links cap).Clash T) {x a l x' a' l' st} (k : Kind (cap := cap) h D x a l) (k' : Kind (cap := cap) h D x' a' l')
    (c : Covers T a st) (c' : Covers T a' st) : a = a' := by
  cases k <;> cases k' <;> first | exact c.symm.trans c' | skip
  any_goals first | (obtain ⟨-, _, _, -, rfl⟩ := c; cases c'; done) | (obtain ⟨-, _, _, -, rfl⟩ := c'; cases c; done)
  obtain ⟨-, _, v, a, rfl⟩ := c
  obtain ⟨-, _, v', a', e⟩ := c'
  obtain ⟨e₁, e₂, -, e⟩ := Stmt.shard.inj e
  have e := congrArg number e
  rw [number_digest, number_digest] at e
  rw [e₁, e₂, Pt.rows.inj (Kit.same_pt n a a' rfl (congrArg (some ∘ Sum.inl) e.symm))]
theorem Covers.back {a st} (q : (links cap).Quiet st.names T T') (c : Covers T' a st) : Covers T a st := by
  cases a <;> try exact c
  obtain ⟨z, n, v, a, rfl⟩ := c
  exact ⟨z, n, v, Kit.back q (Finset.mem_singleton_self _) a (by rw [number_digest]; rfl), rfl⟩
theorem Kind.pairs {x a l st} (k : Kind (cap := cap) h D x a l) (c : Covers T a st) : ∀ p ∈ l, p.pair ∈ st.pairs := by
  cases k with
  | key | labels => cases c; simp [Stmt.pairs]
  | shard _ _ _ _ _ m => obtain ⟨-, _, _, -, rfl⟩ := c; intro p hp; rcases (m p).1 hp with rfl | rfl <;> simp [Stmt.pairs]
theorem pair_mod (p : Pub) : p.pair.1 % 2 ^ 128 = p.pair.1 := Nat.mod_eq_of_lt (by
  have := p.seed.2; have := p.odd.toNat_le; simp only [Pub.pair]; omega)
theorem zero_hashed {o : Pt → Bool} (p : Pub) (a : o (.alpha p.pair) = false) (b : o (.seed p.pair.1) = false) (c : o (.beta p.pair) = false) :
    (hashed (cap := cap) p).Calls o 0 := by
  unfold hashed pub; simp only [pair_mod]
  exact Prog.Calls.map (zero_bind (zero_H a _) fun _ => zero_bind (zero_H b _) fun _ => zero_bind (zero_H c _) fun _ => trivial)
theorem brief_hashed (p : Pub) : Brief (hashed (cap := cap) p) 3 :=
  Brief.map _ ((brief_H ..).bind fun _ => (brief_H ..).bind fun _ => (brief_H ..).bind (b := 0) fun _ => .pure _ _)
theorem can_back {α : Type} (g : Grows T T') {p : Run cap α} {a} (k : p.Calls (fun z => (T z).isNone) 0) (c : Can T' p a) : Can T p a := by
  induction p with
  | ret => exact c
  | draw l f ih => obtain ⟨x, a, b⟩ := c; exact ⟨x, a, ih x (k x) b⟩
  | ask z f ih =>
    obtain ⟨v, a, b⟩ := c
    have : T z ≠ none := by simpa [Option.isSome_iff_ne_none] using k.1
    exact ⟨v, (old g this).symm.trans a, ih v (by simpa using k.2 v) b⟩
theorem pub_eq {g : Full cap} {p p' : Pub} (a : val g (hashed p) = true) (a' : val g (hashed p') = true) (e : p.pair = p'.pair) : p = p' := by
  rw [hashed, val_map] at a a'
  rw [← of_decide_eq_true a, ← of_decide_eq_true a', e, (pair_inj2 e).2.2]
/-- Under keys that carry their hashes, what is covered names the statement. -/
theorem Kind.unique {g : Full cap} {x a l x' a' l'} (k : Kind (cap := cap) h D x a l) (k' : Kind (cap := cap) h D x' a' l')
    (p : ∀ p ∈ l, val g (hashed p) = true) (p' : ∀ p ∈ l', val g (hashed p) = true) (e : a = a') (y : x.F.layout = x'.F.layout) : x = x' := by
  replace y : x.F.ℓ = x'.F.ℓ := congrArg (·.headI.1) y
  cases k <;> cases k' <;> try cases e
  · rename_i a _ b _
    cases pub_eq (p _ (.head _)) (p' _ (.head _)) (Stmt.key.inj e)
    cases bits_inj (show stringBits a = stringBits b by have : 1 * _ + 0 * 320 = 1 * _ + 0 * 320 := y; omega); rfl
  · rename_i a n s _ b n' s' _
    obtain ⟨q, s⟩ := s; obtain ⟨q', s'⟩ := s'
    obtain ⟨e₁, e₂⟩ := Stmt.lookup.inj e
    cases pub_eq (p _ (.head _)) (p' _ (.head _)) e₁
    obtain rfl : n = n' := by simpa using congrArg List.length e₂
    cases bits_inj (show stringBits a = stringBits b by have : 1 * _ + n * 320 = 1 * _ + n * 320 := y; omega)
    obtain rfl : s = s' := funext fun i => by
      obtain ⟨u, v⟩ := Prod.mk.inj (congrFun (List.ofFn_injective e₂) i)
      exact Prod.ext (mul_left_cancel₀ q.α.ne_zero (add_right_cancel (num320_injective u))) (num320_injective v)
    rfl
  · rename_i a n s _ m b n' s' _ m'
    obtain ⟨o, v, s⟩ := s; obtain ⟨o', v', s'⟩ := s'
    obtain ⟨e₁, e₂, -, e₃⟩ := Stmt.shard.inj e
    cases pub_eq (p _ ((m _).2 (.inl rfl))) (p' _ ((m' _).2 (.inl rfl))) e₁
    cases pub_eq (p _ ((m _).2 (.inr rfl))) (p' _ ((m' _).2 (.inr rfl))) e₂
    replace e₃ := rowBytes_inj e₃
    obtain rfl : n = n' := by simpa using congrArg List.length e₃
    cases bits_inj (show stringBits a = stringBits b by have : 2 * _ = 2 * _ := y; omega)
    cases List.ofFn_injective e₃; rfl
def kit (h : ∀ long, Builds long) (D N : ℕ) : Kit cap :=
  ⟨2 ^ 26, N, fun T x st => ∃ a l, Kind h D x a l ∧ (∀ p ∈ l, Can T (hashed p) true) ∧ Covers T a st⟩
theorem kit_fine (ex : KeysExact) (hD : D ≤ 2 ^ 16) (N) : (kit (cap := cap) h D N).Fine where
  pos := Nat.two_pow_pos _
  good _ _ _ := fun ⟨_, _, k, _⟩ => k.good ex hD
  unique T _ _ _ n := fun ⟨_, _, k, p, c⟩ ⟨_, _, k', p', c'⟩ => k.unique k' (fun q m => (p q m).val (brief_hashed q).1 (fill_ext T))
    (fun q m => (p' q m).val (brief_hashed q).1 (fill_ext T)) (k.same n k' c c')
  back T T' x st q kn := fun ⟨a, l, k, p, c⟩ => ⟨a, l, k, fun u m => by
    have s {z} (i : z ∈ [Pt.alpha u.pair, .seed u.pair.1, .beta u.pair]) : (T z).isNone = false := by
      simpa [Option.isSome_iff_ne_none] using kn z (List.mem_flatMap.2 ⟨_, k.pairs c u m, i⟩)
    exact can_back q.1 (zero_hashed u (s (by simp)) (s (by simp)) (s (by simp))) (p u m), c.back q⟩

/-! ## What a string means -/
theorem rows_eq (p p' : Pub) {l : List (F320 × F320)} {e} (n : l.length = 2 ^ (15 + e)) : List.ofFn (rotate p p' (e := e)
    (fun i => (l.map (·.1))[i.val]!) fun i => (l.map (·.2))[i.val]!).rows = if p.odd then l else l.map Prod.swap := by
  unfold rotate
  split <;> refine List.ext_getElem (by simp [n]) fun i a b => ?_
  · simp [b]
  · simp at b; simp [b]; rfl
theorem fits_of {p p' : Pub} (n : p.odd ≠ p'.odd) : ∃ j : ℕ, p.odd = j.bodd ∧ p'.odd = (j + 1).bodd :=
  ⟨p.odd.toNat, by cases p.odd <;> rfl, by revert n; cases p.odd <;> cases p'.odd <;> simp⟩
theorem row_means {long} {o e : Pub} (ho : o.odd = true) (he : e.odd = false) (k k' : Key long) (r : F320 × F320) :
    r.2 = Nets.E k' ((remask o e).1 * Nets.E k r.1 + (remask o e).2) ↔
      ∃ u, label Nets.E ⟨o.odd, k, o.α, o.β⟩ u = r.1 ∧ label Nets.E ⟨e.odd, k', e.α, e.β⟩ u = r.2 := by
  rw [← row_iff Nets.E _ _ ho he]; simp [Row, gamma, delta, remask]
theorem shard_means (ex : KeysExact) {long e} {s : Shard e} {w} (tr : (shards (h long) e).True s (Lists.inK K w)) :
    let k := Task.keys (keys long) (w ∘ .inr)
    Nets.E (k false) s.odd.h = s.odd.c ∧ Nets.E (k true) s.even.h = s.even.c ∧ ∀ r ∈ List.ofFn s.rows,
      r.2 = Nets.E (k true) ((remask s.odd s.even).1 * Nets.E (k false) r.1 + (remask s.odd s.even).2) :=
  have m := (Task.faithful _ (ex long)).2 _ w tr
  ⟨m.1 false, m.1 true, List.forall_mem_ofFn_iff.2 fun r => ((check (h long)).spec _ _ _).1 (m.2.2 r)⟩
theorem turn_means {long e} {p p' : Pub} {l} {s : Shard e} {k : Bool → Key long} (n : p.odd ≠ p'.odd) (o₁ : s.odd = if p.odd then p else p')
    (o₂ : s.even = if p.odd then p' else p) (rows : List.ofFn s.rows = if p.odd then l else l.map Prod.swap)
    (m : Nets.E (k false) s.odd.h = s.odd.c ∧ Nets.E (k true) s.even.h = s.even.c ∧ ∀ r ∈ List.ofFn s.rows,
      r.2 = Nets.E (k true) ((remask s.odd s.even).1 * Nets.E (k false) r.1 + (remask s.odd s.even).2)) :
    (Alternating.labelling (S := Word 127) Nets.E).rel (.rotate p p' l) (k (!p.odd), k p.odd) := by
  rw [o₁, o₂, rows] at m
  obtain ⟨a, b, c⟩ := m
  show Nets.E (k (!p.odd)) p.h = p.c ∧ Nets.E (k p.odd) p'.h = p'.c ∧ _ ∧
    ∀ r ∈ l, ∃ u, label Nets.E ⟨p.odd, k (!p.odd), p.α, p.β⟩ u = r.1 ∧ label Nets.E ⟨p'.odd, k p.odd, p'.α, p'.β⟩ u = r.2
  by_cases o : p.odd = true
  · simp only [if_pos o] at a b c
    refine ⟨by rw [o]; exact a, by rw [o]; exact b, fits_of n, fun r hr => ?_⟩
    have := (row_means o (by simpa [o] using n.symm) _ _ _).1 (c r hr)
    rw [o] at this ⊢; exact this
  · simp only [if_neg o] at a b c
    have o' := Bool.eq_false_iff.2 o
    refine ⟨by rw [o']; exact b, by rw [o']; exact a, fits_of n, fun r hr => ?_⟩
    obtain ⟨u, c₁, c₂⟩ := (row_means (by simpa [o'] using n.symm) o' _ _ _).1 (c _ (List.mem_map_of_mem hr))
    rw [o'] at c₂ ⊢; exact ⟨u, c₂, c₁⟩
theorem means (s : Bool × Claim) (ok : (jobOf (cap := cap) h D s).ok) (ex : KeysExact) {w}
    (tr : (jobOf (cap := cap) h D s).L.True (jobOf (cap := cap) h D s).s (Lists.inK K w)) :
    rel s ⟨_, (jobOf (cap := cap) h D s).read (w ∘ .inr)⟩ := by
  refine ⟨_, dif_pos rfl, ?_⟩
  obtain ⟨long, p | ⟨p, l⟩ | ⟨p, p', l⟩⟩ := s
  · exact ⟨((Task.faithful _ (ex long)).2 _ w tr).1 (), rfl, nofun⟩
  · have m := (Task.faithful _ (ex long)).2 _ w tr
    exact ⟨m.1 (), rfl, fun r hr => by obtain ⟨i, rfl⟩ := List.get_of_mem hr; exact m.2.1 i⟩
  · have m := shard_means (h := h) ex tr
    dsimp only [jobOf, job] at m
    exact turn_means (k := Task.keys (keys long) (w ∘ .inr)) ok.1 (by unfold rotate; split <;> rfl) (by unfold rotate; split <;> rfl)
      (rows_eq p p' ok.2.2) m
theorem fit_message (x : Item cap) (n r : ℕ) : Fit x.z r (x.F.message n r) := fun i hi => by
  unfold Form.message
  cases e : x.z.steps[r]? with
  | none => rfl
  | some s => rw [e] at hi; exact dif_neg (not_lt.2 hi)
theorem decode_fit (x : Item cap) {b π} (e : x.F.decode b = some π) : Fit x.z 0 π.later.m1 ∧ ∀ r, Fit x.z (r.val + 1) (π.later.msgs r) := by
  unfold Form.decode at e
  dsimp only at e
  split at e <;> cases e
  exact ⟨fit_message x _ 0, fun r => fit_message x _ (r.val + 1)⟩
end Vrf.Transparency.Bytes
