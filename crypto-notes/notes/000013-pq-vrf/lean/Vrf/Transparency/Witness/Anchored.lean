import Vrf.Transparency.Witness.Toy
/-! # A small anchored directory, and forks that pass once a check is left out -/
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating Toy

/-! ## The audit with one check left out -/
section Lax
variable {X Key S F Sh C Sd A P : Type} [Field F] [AddCommGroup Sh] {n : ℕ} (c : Cipher Key F Sh) (H : Hash X S F C Sd)
inductive Check | nothing | parity | vacancy | count deriving DecidableEq
structure LaxAudited (z : Check) (shown : List (Says S F Sh)) (g : Gen S F Sh C A) (stop : ℕ) : Prop where
  even : z ≠ .parity → g.pk.odd = false
  distinct : (g.entries.map (·.1)).Nodup
  epochs : ∀ a ∈ g.entries, g.start ≤ a.2.epoch ∧ a.2.epoch < stop
  atStart : ∀ a ∈ g.carried, a.2.epoch = g.start
  anchors : ∀ a ∈ g.anchors, ∃ l, .anchors (H.pub g.pk) l ∈ shown ∧ H.anchorRow g.pk a ∈ l
structure LaxCarried (z : Check) (shown : List (Says S F Sh)) (g g' : Gen S F Sh C A) (γ : (Fin 4 → F) × Sd) : Prop where
  count : z ≠ .count → g'.carried.length = g.anchors.length
  distinct : (g'.carried.map fun a => g'.closing a.1).Nodup
  vacant : z ≠ .vacancy → ∀ a ∈ g'.carried, g'.closing a.1 ∉ g.entries.map (·.1)
  sum : ∑ i ∈ Finset.range (g.entries.length + g'.carried.length), g'.share i = 0
  old : ∀ a ∈ g.entries.zipIdx, ∃ l, .carry (H.pub g.pk) (H.pub g'.pk) γ.1 l ∈ shown ∧ H.carryRow g g' γ.2 true a.2 a.1 ∈ l
  new : ∀ a ∈ g'.carried.zipIdx g.entries.length,
    ∃ l, .carry (H.pub g'.pk) (H.pub g'.pk) γ.1 l ∈ shown ∧ H.carryRow g g' γ.2 false a.2 a.1 ∈ l
def Fork.Lax (z : Check) (o : Fork X Key S F Sh C A P n) (shown : List (Says S F Sh)) (γ : Fin n → (Fin 4 → F) × Sd) : Prop :=
  ((o.g 0).carried = [] ∧ LaxAudited H z shown (o.g (.last n)) (o.top + 1) ∧ ∀ j : Fin n, (o.g j.castSucc).start < (o.g j.succ).start ∧
    LaxAudited H z shown (o.g j.castSucc) (o.g j.succ).start ∧ LaxCarried H z shown (o.g j.castSucc) (o.g j.succ) (γ j)) ∧
  o.e ≤ o.e' ∧ o.e' ≤ o.top ∧ During o.g o.j o.e ∧ During o.g o.j' o.e' ∧
  Accepts c H o.part shown (o.g o.j) o.e o.x o.a ∧ Accepts c H false shown (o.g o.j') o.e' o.x o.a'
/-- With nothing left out this is the audit of Theorem 3. -/
theorem lax_nothing (o : Fork X Key S F Sh C A P n) (shown γ) : o.Lax c H .nothing shown γ ↔ o.Passes c H shown γ :=
  and_congr_left' ⟨fun ⟨a, b, d⟩ => ⟨a, ⟨b.1 nofun, b.2, b.3, b.4, b.5⟩, fun j => let ⟨s, b, r⟩ := d j
      ⟨s, ⟨b.1 nofun, b.2, b.3, b.4, b.5⟩, r.1 nofun, r.2, r.3 nofun, r.4, r.5, r.6⟩⟩,
    fun ⟨a, b, d⟩ => ⟨a, ⟨fun _ => b.1, b.2, b.3, b.4, b.5⟩, fun j => let ⟨s, b, r⟩ := d j
      ⟨s, ⟨fun _ => b.1, b.2, b.3, b.4, b.5⟩, fun _ => r.1, r.2, fun _ => r.3, r.4, r.5, r.6⟩⟩⟩
theorem proved {l : List (Says S F Sh × Key × Key)} (h : ∀ x ∈ l, c.rel x.1 x.2) : ∃ w : Proved c S, w.shown = l.map (·.1) :=
  ⟨l.attachWith _ h, by simp [Proved.shown, List.map_attachWith, ← List.map_attach_eq_pmap, List.attach_map_val (f := fun x : Says S F Sh × Key × Key => x.1)]⟩
theorem at_eq [DecidableEq F] (g : Gen S F Sh C A) (e : ℕ) (y : F) :
    g.at e y = (g.entries.find? fun a => a.1 = y ∧ a.2.epoch ≤ e).map (·.2) := by unfold Gen.at; congr!
theorem sum_indicator {l : List F} (nd : l.Nodup) (u : F) :
    (l.map fun x => if x = u then (1 : ZMod 2) else 0).sum = if u ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    by_cases q : a = u
    · subst q; simp [ih nd.2, nd.1]
    · simp [ih nd.2, q, Ne.symm q]
/-- No fork passes for want of the count of anchors: under the premises of Lemma 4 it follows from the other checks, since each
hashed name occurs in an even number of links and has one anchor at most on each side. -/
theorem count_implied (w : Proved c S) (g g' : Gen S F Sh C A) (stop stop' : ℕ) (γ : (Fin 4 → F) × Sd) (k k' : Key) (st : Setting F Sh)
    (au : H.Audited w.shown g stop) (au' : H.Audited w.shown g' stop') (ca : LaxCarried H .count w.shown g g' γ)
    (good : ¬ Cancels c H (closing g g') γ.1) (nb : ∀ b ∈ suspects c H w.keys ![g, g'] [], ¬ b.Holds c H)
    (m : k ∈ w.keys) (o : c.opens (H.pub g.pk) k) (m' : k' ∈ w.keys) (o' : c.opens (H.pub g'.pk) k') :
    g'.carried.length = g.anchors.length := by
  have s := safe (by simp) nb
  have z := (rows st.2 ca.sum ca.old ca.new (fun κ h => s.key 0 _ _ h ⟨m, o⟩) fun κ h => s.key 1 _ _ h ⟨m', o'⟩).2
  have e : oddLinks c H k k' (closing g g') = ∅ :=
    Finset.not_nonempty_iff_eq_empty.1 fun n => good ⟨k, k', o, o', n, by rw [oddLinks_eq, sum_odd st.2, z]⟩
  have nd : (g.anchors.map (uOf c H k g.pk)).Nodup := ((List.Nodup.of_map _ au.distinct).filter _).map_on fun a ha b hb e =>
    same_label au.distinct (mem_anchors.1 ha).1 (mem_anchors.1 hb).1 (by
      rw [(anchor_label (j := 0) s au ⟨m, o⟩ ha).2, (anchor_label (j := 0) s au ⟨m, o⟩ hb).2]; exact congrArg _ e)
  have nd' : (g'.carried.map (uOf c H k' g'.pk)).Nodup := ((List.Nodup.of_map _ au'.distinct).filter _).map_on fun a ha b hb e =>
    same_label au'.distinct (mem_carried.1 ha).1 (mem_carried.1 hb).1 (by
      rw [(anchor_label (j := 1) s au' ⟨m', o'⟩ (carried_anchor ha)).2, (anchor_label (j := 1) s au' ⟨m', o'⟩ (carried_anchor hb)).2]
      exact congrArg _ e)
  refine (List.length_map _).symm.trans (((List.perm_ext_iff_of_nodup nd' nd).2 fun u => ?_).length_eq.trans (List.length_map _))
  have := sum_odd (M := ZMod 2) CharTwo.add_self_eq_zero (fun z : Link F => if z.2.1 = u then 1 else 0)
    (given c H g k ++ taken c H g g' k k')
  rw [← oddLinks_eq, e, Finset.sum_empty] at this
  have sp := (List.filter_append_perm (fun a => decide (a.2.kind ≠ .update)) g.entries).map
    (fun a => if uOf c H k g.pk a = u then (1 : ZMod 2) else 0) |>.sum_eq
  have h1 := sum_indicator nd u
  have h2 := sum_indicator nd' u
  simp only [given, taken, List.map_append, List.sum_append, List.map_map, Function.comp_def, gives_eq, takes_eq, Gen.anchors,
    ne_eq, decide_not, Bool.not_not] at this sp h1 h2 ⊢
  rw [← sp, h1, h2, add_assoc, ← add_assoc (List.sum _), CharTwo.add_self_eq_zero, zero_add] at this
  split_ifs at this with a b b
  · exact iff_of_true b a
  · exact absurd this (by decide)
  · exact absurd this (by decide)
  · exact iff_of_false b a
end Lax

namespace Small
deriving instance DecidableEq for Pk, Entry
abbrev Gn := Gen Bool F8 F8 F8 Unit
abbrev Fk := Fork F8 F8 Bool F8 F8 F8 Unit (F8 × F8)
def c : Cipher F8 F8 F8 := ⟨F8.E, id, (·⁻¹), .id _⟩
/-- The key of a generation is its `c`, the pointer of an honest entry at `y` is `next y`, and the digest is `dig` of the commitment. -/
def hash (next : F8 → F8) (dig : F8 → F8 := id) : Hash F8 Bool F8 F8 Unit where
  name := id
  seed _ := 0
  mask _ := (1, 0)
  points p y := ![y, y + 1, y + 2, y + 3, 5 * (next y + 2 * y + p.c)]
  digest a := dig a.2.2.com
  pad _ i := ⟨Fin.ofNat 8 i⟩
variable (H : Hash F8 Bool F8 F8 Unit)
def key (p : Pk Bool F8) (y : F8) (k : Kind) (com : F8) (e : ℕ) : Opening F8 F8 := ⟨c.r p.c (H.points p y 0), k, com, e⟩
def entry (p : Pk Bool F8) (y u d : F8) (k : Kind) (com : F8) (e : ℕ) : F8 × Entry F8 F8 := (rebuild c H u p y d (key H p y k com e)).2
/-- The share that the circuit accepts. -/
def share (γ : Fin 4 → F8) (k k' : F8) (a : CarryRow F8 F8) : F8 := (if a.gives then c.G γ (c.given k a) else 0) +
  (if a.takes then c.G γ (c.taken k a) else 0) + c.short (c.E k' a.m₀ + c.E k' a.m₁)
def shared (γ : Fin 4 → F8) (g g' : Gn) : Gn := { g' with
  share := fun i => List.getD ((g.entries.zipIdx.map fun a => share γ g.pk.c g'.pk.c (H.carryRow g g' () true a.2 a.1)) ++
    (g'.carried.zipIdx g.entries.length).map fun a => share γ g'.pk.c g'.pk.c (H.carryRow g g' () false a.2 a.1)) i 0 }
def anchorsOf (g : Gn) : Says Bool F8 F8 × F8 × F8 := (.anchors (H.pub g.pk) (g.anchors.map (H.anchorRow g.pk)), g.pk.c, g.pk.c)
def proofs (γ : Fin 4 → F8) (g g' : Gn) : List (Says Bool F8 F8 × F8 × F8) := [anchorsOf H g, anchorsOf H g',
  (.carry (H.pub g.pk) (H.pub g'.pk) γ (g.entries.zipIdx.map fun a => H.carryRow g g' () true a.2 a.1), g.pk.c, g'.pk.c),
  (.carry (H.pub g'.pk) (H.pub g'.pk) γ ((g'.carried.zipIdx g.entries.length).map fun a => H.carryRow g g' () false a.2 a.1),
    g'.pk.c, g'.pk.c), (.direct (H.pub g.pk) [], g.pk.c, g.pk.c), (.direct (H.pub g'.pk) [], g'.pk.c, g'.pk.c)]
instance (s w) : Decidable (c.rel (S := Bool) s w) := by
  cases s <;> unfold Cipher.rel Cipher.opens <;> simp only [Cipher.anchorOk, Cipher.carryOk] <;> infer_instance
instance back (st x) : ∀ d l, Decidable (Back c H st x d l)
  | _, [] => by unfold Back; infer_instance
  | _, a :: l => by unfold Back; have := back st x a.2.2.1 l; exact instDecidableAnd (dq := instDecidableAnd
      (dq := if h : a.2.2.2.kind = .update then decidable_of_iff _ (iff_of_eq (if_pos h).symm)
        else decidable_of_iff (l.isEmpty = true) (by simp [h])))
theorem setting : Setting F8 F8 := ⟨inferInstance, F8.two⟩
theorem few : c.Few 1 := fun h _ => Set.encard_le_one_iff.2 fun _ _ a b => F8.E_key h _ _ (a.trans b.symm)
variable {H}
theorem no_break {n : ℕ} {ks} {g : Fin (n + 1) → Gn} {seen : List (Placed Bool F8 F8 × F8)}
    (h : ∀ a ∈ seen.map (·.1), ∀ b ∈ seen.map (·.1) ++ (List.finRange (n + 1)).flatMap fun j => (g j).entries.map ((g j).pk, ·),
      H.digest a = H.digest b → a = b) : ∀ b ∈ suspects c H ks g seen, ¬ b.Holds c H := by
  intro b m hb
  rcases b with _ | _ | ⟨a, b⟩
  · exact hb.1 (F8.E_key _ _ _ hb.2)
  · exact hb.1 (F8.E_key _ _ _ hb.2)
  · simp only [suspects, List.mem_append, List.mem_flatMap, List.mem_map, reduceCtorEq, and_false, exists_false, false_or,
      Break.digest.injEq] at m h
    obtain ⟨x, hx, y, hy, rfl, rfl⟩ := m
    exact hb.1 (h _ ⟨x, hx, rfl⟩ _ hy hb.2)
theorem no_cancel {g g' : Gn} (s : H.seed = fun _ => 0) (γ)
    (h : ∀ z ∈ given c H g g.pk.c ++ taken c H g g' g.pk.c g'.pk.c, ¬ Odd ((given c H g g.pk.c ++ taken c H g g' g.pk.c g'.pk.c).count z)) :
    ¬ Cancels c H (closing g g') γ := by
  rintro ⟨k, k', o, o', ⟨z, m⟩, -⟩
  have e (k : F8) : F8.E k 0 = k := by revert k; decide +kernel
  obtain rfl : k = g.pk.c := (e k).symm.trans (by simpa [Cipher.opens, Hash.pub, s, c, closing] using o)
  obtain rfl : k' = g'.pk.c := (e k').symm.trans (by simpa [Cipher.opens, Hash.pub, s, c, closing] using o')
  simp only [oddLinks_eq, Finset.mem_filter, List.mem_toFinset] at m
  exact h z m.1 (by convert m.2)
theorem audited {z shown} {g : Gn} {stop} (m : (anchorsOf H g).1 ∈ shown) (h : (z ≠ .parity → g.pk.odd = false) ∧
    (g.entries.map (·.1)).Nodup ∧ (∀ a ∈ g.entries, g.start ≤ a.2.epoch ∧ a.2.epoch < stop) ∧ ∀ a ∈ g.carried, a.2.epoch = g.start) :
    LaxAudited H z shown g stop := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ a => ⟨_, m, List.mem_map_of_mem a⟩⟩
theorem present {st shown} {g : Gn} {e x y d o l past} (h : g.start ≤ e ∧
    (((Answer.present y d (o :: l) past).history c H x g.pk).map (·.2.2.epoch)).Pairwise (· < ·) ∧
    ((Answer.present y d (o :: l) past).history c H x g.pk).length ≠ 0 ∧ o.kind ≠ .update ∧ (∀ o' ∈ l, o'.kind = .update) ∧ (if o.kind = .carried then Back c H st x d past else past.isEmpty) ∧
    ∀ b ∈ ((follow c H x g.pk y d (o :: l)).2, none) :: (follow c H x g.pk y d (o :: l)).1.map fun b => (b.1.2.1, some (H.digest b.1)),
      ((g.entries.find? fun a => a.1 = b.1 ∧ a.2.epoch ≤ e).map (·.2)).map (fun a => H.digest (g.pk, b.1, a)) = b.2) :
    Accepts c H st shown g e x (.present y d (o :: l) past) := by
  simp only [List.forall_mem_cons, List.forall_mem_map, ← at_eq, List.isEmpty_iff] at h
  obtain ⟨a, b, n, d, e, f, g⟩ := h
  exact ⟨a, b, fun z => n (congrArg _ z), o, l, rfl, d, e, f, g.2, g.1⟩
/-- Two generations with the shares and proofs of an honest prover. -/
def two (H : Hash F8 Bool F8 F8 Unit) (γ : Fin 4 → F8) (g g' : Gn) (top : ℕ) (x : F8) (j : Fin 2) (e : ℕ) (a a' : Answer F8 Bool F8 F8)
    (part : Bool) : Fk 1 := ⟨![g, shared H γ g g'], top, proofs H γ g (shared H γ g g'), x, j, 1, e, top, a, a', part⟩
theorem rotated {z γ} {g g' : Gn} (h : (z ≠ .count → g'.carried.length = g.anchors.length) ∧ (g'.carried.map fun a => g'.closing a.1).Nodup ∧
    (z ≠ .vacancy → ∀ a ∈ g'.carried, g'.closing a.1 ∉ g.entries.map (·.1)) ∧
    ((List.range (g.entries.length + g'.carried.length)).map g'.share).sum = 0) :
    LaxCarried H z ((proofs H γ g g').map (·.1)) g g' (γ, ()) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ a => ⟨_, .tail _ (.tail _ (.head _)), List.mem_map_of_mem a⟩,
    fun _ a => ⟨_, .tail _ (.tail _ (.tail _ (.head _))), List.mem_map_of_mem a⟩⟩
instance {n} (g : Fin (n + 1) → Gn) (j e) : Decidable (During g j e) := by unfold During; infer_instance
instance {n} (o : Fk n) : Decidable (o.Agrees c H) := by unfold Fork.Agrees; infer_instance
/-- All proofs hold, the audit without `z` passes, and no listed break holds. -/
def Stands (H : Hash F8 Bool F8 F8 Unit) (z : Check) {n : ℕ} (o : Fk n) (γ : Fin n → (Fin 4 → F8) × Unit) : Prop :=
  ∃ w : Proved c Bool, w.shown = o.proofs.map (·.1) ∧ o.Lax c H z w.shown γ ∧ ∀ b ∈ o.suspects c H w.keys, ¬ b.Holds c H
/-- The checks on one generation that need no proof. -/
def Tidy (z : Check) (g : Gn) (stop : ℕ) : Prop := (z ≠ .parity → g.pk.odd = false) ∧ (g.entries.map (·.1)).Nodup ∧
  (∀ a ∈ g.entries, g.start ≤ a.2.epoch ∧ a.2.epoch < stop) ∧ ∀ a ∈ g.carried, a.2.epoch = g.start
instance (z g stop) : Decidable (Tidy z g stop) := by unfold Tidy; infer_instance
theorem stands_two {z γ g g' top x j e a a' part} (h : (∀ x ∈ proofs H γ g (shared H γ g g'), c.rel x.1 x.2) ∧ g.carried.isEmpty ∧
      g.start < g'.start ∧ Tidy z g g'.start ∧ Tidy z (shared H γ g g') (top + 1) ∧
      e ≤ top ∧ During ![g, shared H γ g g'] j e ∧ During ![g, shared H γ g g'] 1 top)
    (ca : LaxCarried H z ((proofs H γ g (shared H γ g g')).map (·.1)) g (shared H γ g g') (γ, ()))
    (ac : ∀ l, Accepts c H part l (![g, shared H γ g g'] j) e x a) (ac' : ∀ l, Accepts c H false l (shared H γ g g') top x a')
    (nb : ∀ ks, ∀ b ∈ (two H γ g g' top x j e a a' part).suspects c H ks, ¬ b.Holds c H) :
    Stands H z (two H γ g g' top x j e a a' part) fun _ => (γ, ()) :=
  let ⟨r, f, s, u, u', d⟩ := h
  let ⟨w, e⟩ := proved c r
  ⟨w, e, e ▸ ⟨⟨List.isEmpty_iff.1 f, audited (.tail _ (.head _)) u', Fin.forall_fin_one.2 ⟨s, audited (.head _) u, ca⟩⟩,
    d.1, le_rfl, d.2.1, d.2.2, ac _, ac' _⟩, nb _⟩

def p₀ : Pk Bool F8 := ⟨false, false, 1⟩
def p₁ : Pk Bool F8 := ⟨false, true, 3⟩
def γ₀ : Fin 4 → F8 := ![1, 2, 1, 6]

/-! ## An honest directory
Two names are registered at epoch 0 and the first is updated at epoch 1. A rotation at epoch 2 carries both, and the first is
updated again at epoch 3. -/
def H₀ := hash (2 * ·)
def old : Gn := ⟨p₀, 0, [entry H₀ p₀ 3 1 0 .registered 1 0, entry H₀ p₀ 5 2 0 .registered 5 0, entry H₀ p₀ 6 1 1 .update 2 1], id, fun _ => 0, ()⟩
def new : Gn := ⟨p₁, 2, [entry H₀ p₁ 1 1 2 .carried 3 2, entry H₀ p₁ 2 1 2 .update 4 3, entry H₀ p₁ 7 2 5 .carried 6 2],
  fun y => if y = 1 then 7 else 1, fun _ => 0, ()⟩
def full : Answer F8 Bool F8 F8 := .present 1 2 [key H₀ p₁ 1 .carried 3 2, key H₀ p₁ 2 .update 4 3]
  [(p₀, 6, 1, key H₀ p₀ 6 .update 2 1), (p₀, 3, 0, key H₀ p₀ 3 .registered 1 0)]
def before : Fk 1 := two H₀ γ₀ old new 3 1 0 1 (.present 3 0 [key H₀ p₀ 3 .registered 1 0, key H₀ p₀ 6 .update 2 1] []) full false
def short : Fk 1 := two H₀ γ₀ old new 3 1 1 2 (.present 1 2 [key H₀ p₁ 1 .carried 3 2] [(p₀, 6, 1, key H₀ p₀ 6 .update 2 1)]) full true
/-- The premises of `Grows` hold together, for lookups before and after the rotation with histories of two and three records. -/
theorem honest : Stands H₀ .nothing before (fun _ => (γ₀, ())) ∧ (∀ i γ, ¬ Cancels c H₀ (before.closing i) γ) ∧ before.Small 6 ∧
    before.Agrees c H₀ ∧ (before.a.history c H₀ 1 p₀).length = 2 ∧ (before.a'.history c H₀ 1 p₁).length = 3 :=
  ⟨stands_two (by decide +kernel) (rotated (by decide +kernel)) (fun _ => present (by decide +kernel))
    (fun _ => present (by decide +kernel)) fun _ => no_break (by decide +kernel),
    Fin.forall_fin_one.2 fun γ => no_cancel rfl γ (by decide +kernel), by unfold Fork.Small; decide +kernel,
    by decide +kernel, by decide +kernel⟩
/-- Its proofs include the two proofs of knowledge. -/
theorem honest_knows : before.Knows H₀ fun _ => ((1, 1), (3, 3)) :=
  Fin.forall_fin_one.2 (List.subset_append_right (List.take 4 before.proofs) _)
/-- A client that stops after one record gets the last record up to its epoch, and not the whole history. -/
theorem honest_part : Stands H₀ .nothing short (fun _ => (γ₀, ())) ∧ short.Agrees c H₀ ∧ (short.a.history c H₀ 1 p₁).length = 1 ∧
    ¬ ({ short with part := false } : Fk 1).Agrees c H₀ :=
  ⟨stands_two (by decide +kernel) (rotated (by decide +kernel)) (fun _ => present (by decide +kernel))
    (fun _ => present (by decide +kernel)) fun _ => no_break (by decide +kernel),
    by decide +kernel⟩

/-! ## Forks -/
/-- The closing label is chosen after the challenge, so that the dropped update cancels. -/
def late : Fk 1 := two H₀ γ₀ { old with entries := [entry H₀ p₀ 3 1 0 .registered 1 0, entry H₀ p₀ 6 1 1 .update 2 1] }
  { new with entries := [entry H₀ p₁ 1 1 1 .carried 3 2], closing := fun _ => 4 } 2 1 0 1 before.a
  (.present 1 1 [key H₀ p₁ 1 .carried 3 2] [(p₀, 3, 0, key H₀ p₀ 3 .registered 1 0)]) false
theorem late_links : Stands H₀ .nothing late (fun _ => (γ₀, ())) ∧ ¬ late.Agrees c H₀ :=
  ⟨stands_two (by decide +kernel) (rotated (by decide +kernel)) (fun _ => present (by decide +kernel))
    (fun _ => present (by decide +kernel)) fun _ => no_break (by decide +kernel),
    by decide +kernel⟩
/-- The new anchor closes at a planted update, and leads back to another registration. The planted update gives the same link as
the true one, which neither client opens. -/
def H₁ := hash fun y => if y = 3 then 6 else 7
def closed : Fk 1 := two H₁ γ₀
  ⟨p₀, 0, [entry H₁ p₀ 3 1 0 .registered 1 0, entry H₁ p₀ 5 1 4 .update 2 1, entry H₁ p₀ 6 1 1 .update 2 1], id, fun _ => 0, ()⟩
  ⟨p₁, 2, [entry H₁ p₁ 1 1 4 .carried 3 2], fun _ => 5, fun _ => 0, ()⟩ 2 1 0 0 (.present 3 0 [key H₁ p₀ 3 .registered 1 0] [])
  (.present 1 4 [key H₁ p₁ 1 .carried 3 2] [(p₀, 3, 0, key H₁ p₀ 3 .registered 4 0)]) false
theorem without_vacancy : Stands H₁ .vacancy closed (fun _ => (γ₀, ())) ∧ (∀ i γ, ¬ Cancels c H₁ (closed.closing i) γ) ∧
    ¬ closed.Agrees c H₁ :=
  ⟨stands_two (by decide +kernel) (rotated (by decide +kernel)) (fun _ => present (by decide +kernel))
    (fun _ => present (by decide +kernel)) fun _ => no_break (by decide +kernel),
    Fin.forall_fin_one.2 fun γ => no_cancel rfl γ (by decide +kernel), by decide +kernel⟩
/-- Under an odd key a direct proof shows another label than the anchor's, so a registered name is shown absent. -/
def odd : Gn := ⟨⟨true, false, 1⟩, 0, [entry H₀ ⟨true, false, 1⟩ 3 1 0 .registered 1 0], id, fun _ => 0, ()⟩
def denied : Fk 0 := ⟨![odd], 0, [anchorsOf H₀ odd, (.direct (H₀.pub odd.pk) [(1, 0)], 1, 1)], 1, 0, 0, 0, 0,
  .present 3 0 [key H₀ odd.pk 3 .registered 1 0] [], .absent 0, false⟩
theorem without_parity : Stands H₀ .parity denied nofun ∧ ¬ denied.Agrees c H₀ := by
  obtain ⟨w, e⟩ := proved c (l := denied.proofs) (by decide +kernel)
  refine ⟨⟨w, e, e ▸ ⟨⟨rfl, audited (.head _) (by decide +kernel), nofun⟩, le_rfl, le_rfl, by decide +kernel, by decide +kernel,
    present (by decide +kernel), le_rfl, .nil, ⟨_, .tail _ (.head _), .head _⟩, ?_⟩, no_break (by decide +kernel)⟩, by decide +kernel⟩
  beta_reduce; rw [at_eq]; decide +kernel

/-! ## The game -/
/-- With a digest that forgets the commitment, the server shows two values for one registration. -/
def H₂ := hash (2 * ·) fun _ => 0
def lone : Gn := ⟨p₀, 0, [entry H₂ p₀ 3 1 0 .registered 1 0], id, fun _ => 0, ()⟩
def twoFaced : Fk 0 := ⟨![lone], 0, [anchorsOf H₂ lone], 1, 0, 0, 0, 0, .present 3 0 [key H₂ p₀ 3 .registered 1 0] [],
  .present 3 0 [key H₂ p₀ 3 .registered 2 0] [], false⟩
theorem game_won (E) : forks (G := Empty) (R := fun _ => Unit) c H₂ (sent _) E (pure twoFaced) 2 = 1 :=
  wins_one E ⟨by decide +kernel, by unfold Fork.Small; decide +kernel, (lax_nothing ..).1 ⟨⟨rfl, audited (.head _) (by decide +kernel), nofun⟩,
    le_rfl, le_rfl, by decide +kernel, by decide +kernel, present (by decide +kernel), present (by decide +kernel)⟩, by decide +kernel⟩

/-! ## With paths -/
def T₀ : Merkle.Tree (Pk Bool F8) F8 F8 (Free (Pk Bool F8) F8 F8) := free F8.bits
def all (g : Gn) (e : ℕ) := (List.finRange 8).map fun i => T₀.path ⟨i⟩ T₀.bits (g.leaves H₀ e)
def rooted : Rooted F8 F8 Bool F8 F8 F8 Unit (F8 × F8) (Free (Pk Bool F8) F8 F8) 1 :=
  ⟨before, fun e => if e < 2 then T₀.root p₀ (old.leaves H₀ e) else T₀.root p₁ (new.leaves H₀ e), p₀, p₁, all old 1, all new 3⟩
theorem reads {st shown} {g : Gn} {e x a} (nd : (g.entries.map (·.1)).Nodup) (h : Accepts c H₀ st shown g e x a) :
    Reads c H₀ st shown g.pk (T₀.Shows (T₀.root g.pk (g.leaves H₀ e)) g.pk (all g e)) x a :=
  (h.2.mono fun y _ v => by
    have := shows (T := T₀) free_apart g.pk (leaves_nodup (H := H₀) nd e) (ys := (List.finRange 8).map F8.mk)
      (List.mem_map_of_mem (List.mem_finRange y.v))
    rw [List.map_map, find_leaves] at this
    exact v ▸ this).1
/-- The premises of `Rooted.Grows` hold together on the honest directory. -/
theorem honest_rooted : ∃ w : Proved c Bool, T₀.Apart ∧ rooted.Passes c H₀ T₀ w.shown (fun _ => (γ₀, ())) ∧
    (∀ b ∈ rooted.suspects c H₀ T₀ w.keys, ¬ Sum.elim (·.Holds c H₀) T₀.Holds b) ∧ (rooted.a.history c H₀ 1 rooted.pk).length = 2 := by
  obtain ⟨⟨w, -, p, nb⟩, -, -, -, len, -⟩ := honest
  obtain ⟨p, l1, l2, d1, d2, a1, a2⟩ := (lax_nothing ..).1 p
  refine ⟨w, free_apart, ⟨p, Fin.forall_fin_two.2 ⟨fun e d _ => if_pos (d.2 1 (by decide)), fun e d _ => if_neg (not_lt.2 d.1)⟩,
    l1, l2, d1, d2, reads (by decide +kernel) a1, reads (g := shared H₀ γ₀ old new) (by decide +kernel) a2⟩, ?_, len⟩
  exact List.forall_mem_append.2 ⟨List.forall_mem_map.2 nb, List.forall_mem_map.2 fun b _ => free_safe _ b⟩
end Small
end Vrf.Transparency.Anchored
