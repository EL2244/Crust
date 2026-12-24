import VrfRefine.Rotatable.Proof.List.Verifier
/-! # The sender, and one round of the rows -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

variable {cap : ℕ} (g : Table cap) {z : Size}
/-- Messages that follow a rule on the challenges so far. -/
theorem exists_said (h : ℕ) (say : List K → Fin 2 → K) : ∃ m, ∀ j, m j = say ((talk g z h m j).2.map Prod.fst) := by
  let T : ℕ → ℕ × List K := fun j => j.rec (h, [0]) fun j x =>
    let r := val g (Form.step (z := z) (z.steps.length - j) x.1 (say x.2)); (r.1, r.2 :: x.2)
  refine ⟨fun j => say (T j).2, fun j => congrArg say ?_⟩
  suffices dg g z h (fun j => say (T j).2) j = (T j).1 ∧ (talk g z h (fun j => say (T j).2) j).2.map Prod.fst = (T j).2 from this.2.symm
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih => rw [dg, talk, List.map_cons, ih.2, talk_fst g j, ih.1]; exact ⟨rfl, rfl⟩
theorem off_mono {i j : ℕ} (h : i ≤ j) : off z i ≤ off z j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [off, List.take_add]
variable (z) in
/-- The sender that began as s₀ has sent the messages m before step j. -/
structure Told (m : ℕ → Fin 2 → K) (s₀ s : vole.channel.Sender) (j : ℕ) : Prop where
  (pads : s.pads = s₀.pads) (stock : s₀.pads.val.length = Bytes.pads z) (length : s.sent.val.length = off z j)
  digest : dig s.transcript = dg g z (dig s₀.transcript) m j
  sent : ∀ k < j, ∀ a, z.steps[k]? = some a → ∀ i : Fin 2, i.val < a.size → fv s.sent.val (off z k + i) = m k i
variable {g} [Y : Ext] (hX : Computes Y g) {m : ℕ → Fin 2 → K} {s₀ s : vole.channel.Sender} {j : ℕ} {a : z.Step}
  (hs : Told g z m s₀ s j) (e : z.steps[j]? = some a)
local notation "c₀" => ch g z (dig (vole.channel.Sender.transcript s₀)) m j
local notation "u₀" => Lists.pads (fun a => fv (alloc.vec.Vec.val (vole.channel.Sender.pads s₀)) (padNo a)) a
include hX hs e in
theorem sender_absorb_spec (s' : vole.channel.Sender) (p : Slice U128) (h1 : s'.transcript = s.transcript) (h2 : s'.pads = s.pads)
    (h3 : s'.sent.val = s.sent.val ++ p.val) (lp : p.val.length = a.size) (hp : ∀ i : Fin 2, i.val < a.size → fv p.val i = m j i) :
    vole.channel.Sender.absorb s' p ⦃ t s'' => fe t = c₀ ∧ Told g z m s₀ s'' (j + 1) ⦄ := by
  unfold vole.channel.Sender.absorb hash.inner
  step with Computes.inner hX as ⟨t, d, ht, hd⟩
  step as ⟨t', et⟩
  obtain ⟨e1, e2⟩ := talk_step g (h := dig s₀.transcript) (m := m) e
  have : a.size ≤ 2 := by cases a <;> simp [Size.Step.size]
  have : ((List.ofFn (m j)).take a.size).map Gf.word = nats p.val := List.ext_getElem (by simp; omega) fun i a1 a2 => by
    have : i < a.size := by simp at a2; omega
    rw [List.getElem_map, List.getElem_take, List.getElem_ofFn, ← hp _ this, fv, word_fe, getElem!_pos p.val i (by omega)]; simp [nats]
  rw [this, ← hs.digest, ← h1] at e1 e2
  refine ⟨by rw [e2, et, fe_eq, ht], h2.trans hs.pads, hs.stock, by simp [h3, hs.length, off_succ e, lp], hd.trans e1.symm,
    fun k hk b eb i hi => ?_⟩
  simp only [h3, fv, append_at, hs.length]
  by_cases c : k = j
  · subst c; cases e.symm.trans eb
    rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact hp i hi
  · have := off_mono (z := z) (show k + 1 ≤ j by omega)
    rw [if_pos (by rw [off_succ eb] at this; omega)]; exact hs.sent k (by omega) b eb i hi
omit Y in
theorem pad_spec (s : vole.channel.Sender) (x) (n : s.sent.val.length < s.pads.val.length) : vole.channel.Sender.pad s x
    ⦃ y s' => fe y = fe x + fv s.pads.val s.sent.val.length ∧ s'.transcript = s.transcript ∧ s'.pads = s.pads ∧
      s'.sent.val = s.sent.val ++ [y] ⦄ := by
  have := s.pads.property
  unfold vole.channel.Sender.pad
  step as ⟨p, hp⟩; step as ⟨y, hy⟩; step as ⟨v, hv⟩; step as ⟨b, hb⟩
  simp [hb, hy, hp, hv, fv]
include hX hs e
theorem sender_challenge_spec (n : a.size = 0) :
    vole.channel.Sender.challenge s ⦃ t s' => fe t = c₀ ∧ Told g z m s₀ s' (j + 1) ⦄ := by
  simp only [vole.channel.Sender.challenge, lift, bind_tc_ok]
  exact sender_absorb_spec hX hs e _ _ rfl rfl (List.append_nil _).symm n.symm fun i hi => by omega
theorem send_one_spec (n : a.size = 1) (x) {y} (hm : m j = ![fe x, y] + u₀) :
    vole.channel.Sender.send_one s x ⦃ t s' => fe t = c₀ ∧ Told g z m s₀ s' (j + 1) ⦄ := by
  have := off_le (z := z) (j + 1); have := off_succ e; have := hs.length; have := hs.stock
  unfold vole.channel.Sender.send_one
  refine spec_bind (pad_spec s x (by rw [hs.pads]; omega)) fun ⟨p, s1⟩ ⟨h0, h1, h2, h3⟩ => ?_
  simp only [lift, bind_tc_ok]
  refine sender_absorb_spec hX hs e _ _ h1 h2 h3 n.symm fun i hi => ?_
  obtain rfl : i = 0 := Fin.ext (by omega)
  rw [hm, Pi.add_apply, pads_eq e, if_pos hi, ← hs.length, ← hs.pads]; exact h0
theorem send_two_spec (n : a.size = 2) (x y) (hm : m j = ![fe x, fe y] + u₀) :
    vole.channel.Sender.send_two s x y ⦃ t s' => fe t = c₀ ∧ Told g z m s₀ s' (j + 1) ⦄ := by
  have := off_le (z := z) (j + 1); have := off_succ e; have := hs.length; have := hs.stock
  unfold vole.channel.Sender.send_two
  refine spec_bind (pad_spec s x (by rw [hs.pads]; omega)) fun ⟨p, s1⟩ ⟨h0, h1, h2, h3⟩ => ?_
  refine spec_bind (pad_spec s1 y (by rw [h2, h3, hs.pads]; simp; omega)) fun ⟨q, s2⟩ ⟨k0, k1, k2, k3⟩ => ?_
  simp only [lift, bind_tc_ok]
  refine sender_absorb_spec hX hs e _ _ (k1.trans h1) (k2.trans h2) (by rw [k3, h3, List.append_assoc]; rfl) n.symm fun i hi => ?_
  rw [hm, Pi.add_apply, pads_eq e, if_pos hi, ← hs.length, ← hs.pads]
  fin_cases i
  · exact h0
  · rw [h3, h2, List.length_append] at k0; exact k0
omit e in
theorem sender_challenges_spec (n : Usize) (e : ∀ k < n.val, ∃ a, z.steps[j + k]? = some a ∧ a.size = 0) : list.prover.challenges s n
    ⦃ l s' => l.val.length = n.val ∧ (∀ k < n.val, fv l.val k = ch g z (dig s₀.transcript) m (j + k)) ∧ Told g z m s₀ s' (j + n.val) ⦄ := by
  refine index_loop _ (fun k (x : vole.channel.Sender × alloc.vec.Vec U128) => x.2.val.length = k ∧
    (∀ i < k, fv x.2.val i = ch g z (dig s₀.transcript) m (j + i)) ∧ Told g z m s₀ x.1 (j + k)) _ _ _ _ (by simp) ⟨rfl, by simp, hs⟩ ?_ ?_
  · rintro k it it' ⟨r, l⟩ hk e' ⟨h1, h2, h3⟩
    obtain ⟨a, ea, na⟩ := e k hk
    loop_body list.prover.challenges_loop.body e'
    step with sender_challenge_spec hX h3 ea na as ⟨t, r', ht, hr'⟩; step as ⟨l', hl⟩
    refine ⟨_, rfl, by simp [hl, show l.val.length = _ from h1], fun i hi => ?_, hr'⟩
    simp only [hl, fv_push, update_apply, show l.val.length = _ from h1]
    split_ifs with c
    · rw [c, ht]
    · exact h2 i (by omega)
  · rintro it it' ⟨r, l⟩ e' h
    loop_body list.prover.challenges_loop.body e'
    exact ⟨_, rfl, h⟩
/-- The round sends the coefficients of the polynomial whose values at 0, 1 and ∞ are q 0, q 1 and q 2, if the claim is T. -/
theorem round_spec (n : a.size = 2) (c : list.prover.Claim) (k : Usize) (hk : k.val < c.point.val.length) (x : Array U128 3#usize)
    (q : ℕ → K) {T} (hT : T = (1 - fv c.point.val k) * q 0 + fv c.point.val k * q 1) (hc : fv c.point.val k ≠ 0 → fe c.value = T)
    (h0 : fv x.val 0 = q 0)
    (h1 : fv c.point.val k = 0 → fv x.val 1 = q 1) (h2 : fv x.val 2 = q 2) (hm : m j = ![q 0 + q 1 + q 2, q 2] + u₀) :
    list.prover.Claim.round c k x s ⦃ t c' s' => fe t = c₀ ∧ c'.point.val = c.point.val.set k t ∧
      fe c'.value = Sumcheck.eqStep (fv c.point.val k) T (q 0 + q 1 + q 2) (q 2) (fe t) ∧ Told g z m s₀ s' (j + 1) ⦄ := by
  unfold list.prover.Claim.round
  step as ⟨c0, e0⟩; step as ⟨c1, e1⟩; step as ⟨c2, e2⟩; step as ⟨r, er⟩; step as ⟨b, eb⟩
  replace e0 : fe c0 = q 0 := e0 ▸ h0
  replace e2 : fe c2 = q 2 := e2 ▸ h2
  rw [fv, ← er] at hT hc h1 ⊢
  have : (if b = true then (do let g ← arch.poly.Gf128.add c0 c1; arch.poly.Gf128.add g c2) else do
      let g ← arch.poly.Gf128.add c.value c0
      let g1 ← field.gf128.Gf128.invert r
      let g2 ← arch.poly.Gf128.mul g g1
      arch.poly.Gf128.add g2 c2) ⦃ y => fe y = q 0 + q 1 + q 2 ⦄ := by
    split_ifs with z
    · step as ⟨a, ha⟩; step as ⟨y, hy⟩
      rw [hy, ha, e0, e2, ← h1 (by simpa [eb] using z), e1]; rfl
    · step as ⟨a, ha⟩; step as ⟨i, hi⟩; step as ⟨d, hd⟩; step as ⟨y, hy⟩
      have z : fe r ≠ 0 := by simpa [eb] using z
      rw [hy, hd, hi, ha, hc z, hT, e0, e2]; field_simp; linear_combination (q 0 - fe r * q 0) * two_zero
  step with this as ⟨y, hy⟩
  refine spec_bind (send_two_spec hX hs e n y c2 (by rw [hy, e2, hm])) fun ⟨t, s1⟩ ⟨ht, h⟩ => ?_
  step as ⟨_, back, _, hb⟩; step as ⟨a1, g1⟩; step as ⟨a2, g2⟩; step as ⟨a3, g3⟩; step as ⟨a4, g4⟩
  refine ⟨ht, hb _, ?_, h⟩
  simp only [g4, g3, g2, g1, hy, e0, e2, hT, Sumcheck.eqStep, smul_eq_mul]
  linear_combination (-fe r * (q 1 + q 2)) * two_zero
end VrfRefine.Rotatable
