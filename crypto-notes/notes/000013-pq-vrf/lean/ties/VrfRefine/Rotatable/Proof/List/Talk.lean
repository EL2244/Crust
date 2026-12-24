import VrfRefine.Rotatable.Proof.List.Base
import VrfRefine.Rotatable.Proof.List.Model
import VrfRefine.Rotatable.Proof.Loops
/-! # The steps of the talk, and the receiver -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

variable {cap : ℕ} (g : Table cap) {z : Size}
/-- The digest before step j, the challenge after it, and the number of elements sent before it. -/
def dg (z : Size) (h : ℕ) (m : ℕ → Fin 2 → K) : ℕ → ℕ | 0 => h | j + 1 => (talk g z h m j).1.1
def ch (z : Size) (h : ℕ) (m : ℕ → Fin 2 → K) (j : ℕ) : K := (talk g z h m j).1.2
def off (z : Size) (j : ℕ) : ℕ := ((z.steps.take j).map (·.size)).sum
section
variable {h : ℕ} {m : ℕ → Fin 2 → K} {j : ℕ} {a : z.Step}
theorem talk_fst (j : ℕ) : (talk g z h m j).1 = val g (Form.step (z := z) (z.steps.length - j) (dg g z h m j) (m j)) := by
  cases j <;> rfl
theorem talk_step (e : z.steps[j]? = some a) : let p := Pt.inner (dg g z h m j) (((List.ofFn (m j)).take a.size).map Gf.word)
    dg g z h m (j + 1) = out g p 128 256 ∧ ch g z h m j = .ofWord (out g p 0 128) := by
  have := (List.getElem?_eq_some_iff.1 e).1
  simp only [dg, ch, talk_fst g j, Form.step, show z.steps.length - j ≠ 0 by omega, if_false, val_map, val_H,
    show z.steps.length - (z.steps.length - j) = j by omega, sent, e, Option.elim_some]
  exact ⟨field_out _ _ _ _ _ (by omega), by rw [field_out _ _ _ _ _ (by omega)]⟩
theorem dg_end : (talk g z h m z.steps.length).1.1 = dg g z h m z.steps.length := by simp [talk_fst, Form.step]
theorem talk_snd (j : ℕ) : ∃ c l, (talk g z h m j).2 = (c, m j) :: l ∧ l.length = j := by
  induction j with
  | zero => exact ⟨_, _, rfl, rfl⟩
  | succ j ih => obtain ⟨c, l, e, n⟩ := ih; exact ⟨_, _, rfl, by simp [e, n]⟩
theorem off_succ (e : z.steps[j]? = some a) : off z (j + 1) = off z j + a.size := by simp [off, List.take_add_one, e]
theorem off_le (j : ℕ) : off z j ≤ pads z := by
  conv_rhs => rw [pads, ← List.take_append_drop j z.steps, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _
open Classical in
theorem padNo_eq (e : z.steps[j]? = some a) (i : Fin a.size) : padNo ⟨a, i⟩ = off z j + i := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e
  rw [padNo, off]; congr 4
  exact List.Nodup.idxOf_getElem z.count.2.2.2.1 j l
theorem msgAt_eq (e : z.steps[j]? = some a) (l : List K) (i : Fin 2) :
    msgAt z l j i = if i.val < a.size then l.getD (off z j + i) 0 else 0 := by
  simp only [msgAt, e, Option.elim_some]; split_ifs
  · rw [padNo_eq e]
  · rfl
theorem pads_eq (e : z.steps[j]? = some a) (u : ℕ → K) (i : Fin 2) :
    Lists.pads (fun a => u (padNo a)) a i = if i.val < a.size then u (off z j + i) else 0 := by
  simp only [Lists.pads]; split_ifs
  · rw [padNo_eq e]
  · rfl
/-- The steps l are left from place j on. -/
def Left (z : Size) (j : ℕ) (l : List z.Step) : Prop := j ≤ z.steps.length ∧ z.steps.drop j = l
theorem Left.append {l t} (h : Left z j (l ++ t)) : Left z (j + l.length) t := by
  have := congrArg List.length h.2
  exact ⟨by have := h.1; simp at *; omega, by rw [← List.drop_drop, h.2, List.drop_left]⟩
theorem Left.at {l t} (h : Left z j (l ++ t)) {k : ℕ} (hk : k < l.length) : z.steps[j + k]? = some l[k] := by
  rw [← List.getElem?_drop, h.2, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
theorem Left.cons {t} (h : Left z j (a :: t)) : z.steps[j]? = some a ∧ Left z (j + 1) t :=
  ⟨Left.at (l := [a]) h (k := 0) (by simp), Left.append (l := [a]) h⟩
theorem Left.map {n t} {f : Fin n → z.Step} (h : Left z j ((List.finRange n).map f ++ t)) :
    (∀ k : Fin n, z.steps[j + k]? = some (f k)) ∧ Left z (j + n) t :=
  ⟨fun k => by rw [h.at (by simp)]; simp, by simpa using h.append⟩
theorem Left.nil (h : Left z j []) : j = z.steps.length := le_antisymm h.1 (List.drop_eq_nil_iff.1 h.2)
/-- The layers below depth n + 1. -/
def below (z : Size) (n : ℕ) : List z.Step := ((List.finRange z.top).take n).reverse.flatMap z.layer
theorem left_start : (∀ k : Fin z.ν, z.steps[k.val]? = some (.coord k)) ∧ (∀ k : Fin z.outs, z.steps[z.ν + k]? = some (.weight k)) ∧
    Left z (z.ν + z.outs) (below z z.top) := by
  have : Left z 0 ((List.finRange z.ν).map .coord ++ ((List.finRange z.outs).map .weight ++ below z z.top)) :=
    ⟨by simp, by simp [below, Size.steps, List.take_of_length_le]⟩
  simpa using And.intro this.map.1 this.map.2.map
theorem Left.layer (d : Fin z.top) (h : Left z j (below z (d + 1))) : (∀ k : Fin z.ν, z.steps[j + k]? = some (.row d k)) ∧
    z.steps[j + z.ν]? = some (.inner d) ∧ (∀ k : Fin (z.lg d), z.steps[j + z.ν + 1 + k]? = some (.gate d k)) ∧
    z.steps[j + z.ν + 1 + z.lg d]? = some (.ends d) ∧ z.steps[j + z.ν + 1 + z.lg d + 1]? = some (.mu d) ∧
    Left z (j + z.ν + 1 + z.lg d + 1 + 1) (below z d) := by
  have : below z (d + 1) = (List.finRange z.ν).map (.row d) ++
      (.inner d :: ((List.finRange (z.lg d)).map (.gate d) ++ (.ends d :: .mu d :: below z d))) := by
    simp [below, List.take_add_one, Size.layer]
  rw [this] at h
  have b := h.map.2.cons
  have c := b.2.map.2.cons
  exact ⟨h.map.1, b.1, b.2.map.1, c.1, c.2.cons⟩
end

/-! ## The states of the model -/
variable {X R J : Type} (L : Lists K X R J Wire z) (s : L.St) (u : z.Pad → K) (h : ℕ) (m : ℕ → Fin 2 → K)
def st (j : ℕ) : Lists.State K Wire z := L.run s u (talk g z h m j).2
theorem st_succ {j a} (e : z.steps[j]? = some a) :
    st g L s u h m (j + 1) = L.step s (st g L s u h m j) (m j + Lists.pads u a) (ch g z h m j) a := by
  obtain ⟨c, l, e', rfl⟩ := talk_snd g (z := z) (h := h) (m := m) j
  obtain ⟨n, rfl⟩ := List.getElem?_eq_some_iff.1 e
  rw [st, st, talk, e']; exact L.run_cons s u _ _ l n
theorem st_coord (k : ℕ) (hk : k ≤ z.ν) :
    st g L s u h m k = (⟨fun i => if i.val < k then ch g z h m i else 0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [st_succ g L s u h m (left_start.1 ⟨k, hk⟩), ih (by omega)]
    simp only [Lists.step, Lists.openStep, Lists.hiddenStep]
    congr 2; funext i; rw [update_apply]; grind
theorem st_weight (o : List ℕ) (ho : (L.circuit s).out = o.map wr) (k : ℕ) (hk : k ≤ z.outs) : st g L s u h m (z.ν + k) =
    (⟨fun i => ch g z h m i, ∑ i ∈ range k, Pi.single (wr o[i]!) (ch g z h m (z.ν + i)), 0, 0⟩, ⟨0, 0, 0, 0⟩) := by
  induction k with
  | zero => rw [Nat.add_zero, st_coord g L s u h m _ le_rfl]; simp
  | succ k ih =>
    have : k < o.length := by have := L.outs s; rw [ho, List.length_map] at this; omega
    rw [← Nat.add_assoc, st_succ g L s u h m (left_start.2.1 ⟨k, hk⟩), ih (by omega), sum_range_succ]
    simp only [Lists.step, Lists.openStep, Lists.hiddenStep, ho, List.getElem_map, getElem!_pos o k this]

/-! ## The receiver -/
variable {A : Type} {I : vole.ring.Ring A} {v : A → K} {deg : A → ℕ}
variable (z) in
/-- The receiver that began as r₀ stands before step j. -/
structure Before (r₀ r : vole.channel.Receiver A) (j : ℕ) : Prop where
  (sent : r.sent = r₀.sent) (pads : r.pads = r₀.pads) (read : r.read.val = off z j)
  digest : dig r.transcript = dg g z (dig r₀.transcript) (msgAt z (r₀.sent.val.map fe)) j
variable (z deg) in
structure Stocked (r₀ : vole.channel.Receiver A) : Prop where
  (sent : r₀.sent.val.length = pads z) (pads : r₀.pads.val.length = pads z) (deg : ∀ a ∈ r₀.pads.val, deg a ≤ 1)
variable {g} [Y : Ext] (hX : Computes Y g) (hI : Graded I v deg) {r₀ r : vole.channel.Receiver A} {j : ℕ} {a : z.Step}
  (h₀ : Stocked z deg r₀) (hr : Before g z r₀ r j) (e : z.steps[j]? = some a)
local notation "M" => msgAt z (List.map fe (alloc.vec.Vec.val (vole.channel.Receiver.sent r₀))) j +
  Lists.pads (fun a => nth v (alloc.vec.Vec.val (vole.channel.Receiver.pads r₀)) (padNo a)) a
local notation "c₀" => ch g z (dig (vole.channel.Receiver.transcript r₀)) (msgAt z (List.map fe (alloc.vec.Vec.val (vole.channel.Receiver.sent r₀)))) j
omit Y in
theorem msg_words (l : List U128) (n : off z j + a.size ≤ l.length) (e : z.steps[j]? = some a) :
    ((List.ofFn (msgAt z (l.map fe) j)).take a.size).map Gf.word = nats ((l.drop (off z j)).take a.size) := by
  have : a.size ≤ 2 := by cases a <;> simp [Size.Step.size]
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have : i < a.size := by simp at h1; omega
  rw [List.getElem_map, List.getElem_take, List.getElem_ofFn, msgAt_eq e, if_pos this]
  simp [nats, show off z j + i < l.length by omega, word_fe]
include hX hr e in
theorem absorb_spec' (h₀ : off z j + a.size ≤ r₀.sent.val.length) (r' : vole.channel.Receiver A) (p : Slice U128)
    (hp : p.val = (r₀.sent.val.drop (off z j)).take a.size) (h' : r' = { r with read := r'.read }) (hn : r'.read.val = off z j + a.size) :
    vole.channel.Receiver.absorb I r' p ⦃ t r'' => fe t = c₀ ∧ Before g z r₀ r'' (j + 1) ⦄ := by
  unfold vole.channel.Receiver.absorb hash.inner
  step with Computes.inner hX as ⟨t, d, ht, hd⟩
  step as ⟨t', et⟩
  obtain ⟨e1, e2⟩ := talk_step g (h := dig r₀.transcript) (m := msgAt z (r₀.sent.val.map fe)) e
  rw [msg_words _ h₀ e, ← hp, ← hr.digest, show r.transcript = r'.transcript by rw [h']] at e1 e2
  exact ⟨by rw [e2, et, fe_eq, ht], by rw [h']; exact hr.sent, by rw [h']; exact hr.pads, hn.trans (off_succ e).symm, hd.trans e1.symm⟩
include hI h₀ in
omit Y in
theorem unpad_spec (r : vole.channel.Receiver A) (hs : r.sent = r₀.sent) (hp : r.pads = r₀.pads) (n : r.read.val < pads z) :
    vole.channel.Receiver.unpad I r ⦃ x r' => x.1 = r₀.sent.val[r.read.val]! ∧ v x.2 = fv r₀.sent.val r.read.val + nth v r₀.pads.val r.read.val ∧
      deg x.2 ≤ 1 ∧ r' = { r with read := r'.read } ∧ r'.read.val = r.read.val + 1 ⦄ := by
  have := h₀.sent; have := h₀.pads
  unfold vole.channel.Receiver.unpad
  rw [hs, hp]
  step as ⟨p, ep⟩; step with alloc.vec.Vec.index_usize_spec as ⟨t, et⟩; step with Graded.constant hI as ⟨k, hk, dk⟩
  have := h₀.deg t (et ▸ List.getElem_mem _)
  step with Graded.plus hI as ⟨x, hx, dx⟩; step as ⟨i, hi⟩; step as ⟨b, hb⟩
  exact ⟨hb.trans ep, by rw [hx, hk, ep, et, add_comm]; simp [nth, fv, show r.read.val < r₀.pads.val.length by omega], by omega, hi⟩
include hX hr e in
theorem challenge_spec (h₀ : Stocked z deg r₀) (n : a.size = 0) :
    vole.channel.Receiver.challenge I r ⦃ t r' => fe t = c₀ ∧ Before g z r₀ r' (j + 1) ⦄ := by
  simp only [vole.channel.Receiver.challenge, lift, bind_tc_ok]
  exact absorb_spec' hX hr e (by rw [n, h₀.sent]; exact off_le j) _ _ (by simp [n]; rfl) rfl (by simp [n, hr.read])
include hX hI h₀ hr e in
theorem receive_one_spec (n : a.size = 1) : vole.channel.Receiver.receive_one I r
    ⦃ x r' => v x.1 = (M) 0 ∧ deg x.1 ≤ 1 ∧ Before g z r₀ r' (j + 1) ⦄ := by
  have := off_le (z := z) (j + 1); have := off_succ e; have := hr.read; have := h₀.sent
  unfold vole.channel.Receiver.receive_one
  refine spec_bind (unpad_spec hI h₀ r hr.sent hr.pads (by omega)) fun ⟨⟨p, x⟩, r1⟩ ⟨h1, h2, h3, h4, h5⟩ => ?_
  dsimp only at h1 h2 h3 h4 h5
  simp only [lift, bind_tc_ok]
  refine spec_bind (absorb_spec' hX hr e (by omega) r1 _ ?_ h4 (by omega)) fun ⟨t, r2⟩ ⟨_, k⟩ => (spec_ok _).2 ⟨?_, h3, k⟩
  · rw [n, List.take_one_drop_eq_of_lt_length (by omega)]; simp [h1, hr.read, show off z j < r₀.sent.val.length by omega]
  · rw [Pi.add_apply, msgAt_eq e, pads_eq e]; simp [h2, n, ← nth_fe, nth, hr.read]
include hX hI h₀ hr e in
theorem receive_two_spec (n : a.size = 2) : vole.channel.Receiver.receive_two I r ⦃ x r' => v x.1 = (M) 0 ∧ deg x.1 ≤ 1 ∧
    v x.2.1 = (M) 1 ∧ deg x.2.1 ≤ 1 ∧ fe x.2.2 = c₀ ∧ Before g z r₀ r' (j + 1) ⦄ := by
  have := off_le (z := z) (j + 1); have := off_succ e; have := hr.read; have := h₀.sent
  unfold vole.channel.Receiver.receive_two
  refine spec_bind (unpad_spec hI h₀ r hr.sent hr.pads (by omega)) fun ⟨⟨p, x⟩, r1⟩ ⟨h1, h2, h3, h4, h5⟩ => ?_
  dsimp only at h1 h2 h3 h4 h5
  refine spec_bind (unpad_spec hI h₀ r1 (by rw [h4]; exact hr.sent) (by rw [h4]; exact hr.pads) (by omega))
    fun ⟨⟨q, y⟩, r2⟩ ⟨k1, k2, k3, k4, k5⟩ => ?_
  dsimp only at k1 k2 k3 k4 k5
  simp only [lift, bind_tc_ok]
  refine spec_bind (absorb_spec' hX hr e (by omega) r2 _ ?_ (by rw [k4, h4]) (by omega)) fun ⟨t, r2⟩ ⟨k, k'⟩ =>
    (spec_ok _).2 ⟨?_, h3, ?_, k3, k, k'⟩
  · rw [n, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := off z j + 1) (by omega)]
    simp [- List.getElem_cons_drop, h1, k1, h5, hr.read, show off z j < r₀.sent.val.length by omega, show off z j + 1 < r₀.sent.val.length by omega]
  · rw [Pi.add_apply, msgAt_eq e, pads_eq e]; simp [h2, n, ← nth_fe, nth, hr.read]
  · rw [Pi.add_apply, msgAt_eq e, pads_eq e]; simp [k2, h5, n, ← nth_fe, nth, hr.read]
end VrfRefine.Rotatable
