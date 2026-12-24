import VrfRefine.Rotatable.Proof.Verify
/-! # The verifier computes the model's verdict -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust Finset Vrf.Vole.Gadget Vrf.Vole.Shape Classical
variable {cap : ℕ} {g : Table cap} {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z}
variable [X : Ext] {F : Form cap L} {N : ℕ} {Q : Type}

theorem verify_shape (I : vole.Relation Q U128) (x : Q) (p : vole.proof.Proof) {h} (e : I.shape x = ok h) (n : p.shape ≠ h) :
    vole.verify I x p ⦃ r => opt r = none ⦄ := by
  unfold vole.verify
  simp only [e, bind_tc_ok]
  split
  · exact (WP.spec_ok _).2 rfl
  split
  · exact (WP.spec_ok _).2 rfl
  · exact absurd (by cases h; cases hp : p.shape; simp_all) n
omit X
theorem lift_inj : Function.Injective G.lift := Crt.exact_11_121.inj
theorem verify_zero (s : L.St) (π : Proof (F.ops 0)) (h : π.later.c = 0) : val g ((F.ops 0).verify s π) = false := by
  simp only [Ops.verify, val_bind, val_pure]
  cases val g ((F.ops 0).recover π.sent π) with
  | none => rfl
  | some y => simp [Chain.accepts, h]
theorem message_eq (x : ℕ) (t : ℕ) : F.message x t = msgAt z ((List.range (pads z)).map fun i => Gf.ofWord (F.item x 3 i)) t := by
  funext i
  simp only [Form.message, msgAt]
  cases z.steps[t]? with
  | none => rfl
  | some s => exact dite_congr rfl (fun h => by simp [List.getD_eq_getElem?_getD, (fills_pad z).lt ⟨s, i, h⟩]) fun _ => rfl
theorem nodup_copath (c : G.Chal) : (copath c).Nodup := (List.nodup_range' ..).filter _
theorem item_lt (x n i : ℕ) : F.item x n i < 2 ^ (F.layout.getD n 0).1 := field_lt ..
theorem numb_item {ι : Type} [Fintype ι] {pos : ι → ℕ} {n y} (h : Fills pos n) (hy : y < 2 ^ n) : numb pos (bits pos y) = y := by
  rw [numb_bits h.inj h.onto h.lt, Nat.mod_eq_of_lt hy]

attribute [local irreducible] copath
/-- The model's proof for the fields of p and y. -/
structure Decoded (F : Form cap L) (p : vole.proof.Proof) (y : ℕ) (π : Proof (F.ops 0)) : Prop where
  (sent : π.sent = wd p.salt) (fix : π.fix.1 = fun i => bits F.at' (F.item y 0 i.1.val))
  (garbled : π.garbled = fun e => bits maskNo (F.item y 1 (prodNo e)))
  opening : π.opening = (tops (bits spotNo p.challenge.val) 1).map fun q => wd p.seeds.val[(copath (bits spotNo p.challenge.val)).idxOf q]!
  hidden : ∀ i, (π.hidden i).val = F.item y 6 i.val
  later : π.later = ⟨(), fun r => .ofWord (F.item y 2 r.val), F.message y 0, fun r => F.message y (r.val + 1),
    fun k => .ofWord (F.item y 4 k.val), bits spotNo p.challenge.val, word 39 (128 * p.counter.val + p.challenge.val / 2 ^ 121)⟩
theorem decode_eq {p b} (hb : b.length = F.length) (hp : Spells F p (Bytes.number b)) :
    if (copath (bits spotNo p.challenge.val)).length ≤ 106 ∧
      ∀ a ∈ p.seeds.val.drop (copath (bits spotNo p.challenge.val)).length, a.val = 0
    then ∃ π, F.decode b = some π ∧ Decoded F p (Bytes.number b) π else F.decode b = none := by
  obtain ⟨cy, sy, ny⟩ := hp.last
  obtain ⟨ls, gs⟩ := map_range_get (abs := UScalar.val) hp.seeds
  have zero_iff : ∀ n, (∀ a ∈ p.seeds.val.drop n, a.val = 0) ↔ ∀ i < 106, n ≤ i → F.item (Bytes.number b) 5 i = 0 := fun n => by
    refine ⟨fun k i hi hi' => ?_, fun k a m => ?_⟩
    · rw [← gs i hi, getElem!_pos _ i (by omega)]
      exact k _ (List.mem_iff_getElem.2 ⟨i - n, by simp; omega, by simp [hi']⟩)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 m
      rw [List.length_drop] at hi
      rw [← k (n + i) (by omega) (by omega), ← gs _ (by omega), getElem!_pos _ _ (by omega)]; simp
  simp only [zero_iff]
  rw [Form.decode]
  dsimp only
  rw [← cy]
  split_ifs with h h' h'
  · refine ⟨_, rfl, by rw [← word_val, sy], rfl, rfl, List.map_congr_left fun q m => ?_,
      fun i => Nat.mod_eq_of_lt (item_lt (F := F) _ 6 i), by rw [ny]⟩
    rw [← word_val, gs _ ((List.idxOf_lt_length_of_mem ((tops_perm _).mem_iff.1 m)).trans_le h.1)]
  exacts [absurd ⟨hb, h⟩ h', absurd h'.2 h, rfl]
theorem verdict_val [IsEmpty L.NQ] {p y π} (hp : Spells F p y) (hπ : Decoded F p y π) {s f cl} {Δ : K} (hΔ : Δ = G.lift (bits spotNo p.challenge.val))
    (Δ0 : Δ ≠ 0) (rc : val g ((F.ops 0).recover (wd p.salt) π) = some (f, tagsOf F cl)) {d1 d2 d4 : ℕ} {a0 : K}
    (h1 : d1 = firstOf F g s (wd p.salt) f) (h2 : d2 = out g (.second d1 ((p.line_slopes.val.map fe).map Gf.word) (((List.range 4).map
      fun i => lineOf g d1 (F.ℓ + 8 + pads z) cl i + Gf.ofWord (F.item y 2 i) * Δ).map Gf.word)) 0 256)
    {t} (ht : t = talk g z d2 (msgAt z (p.messages.val.map fe)) z.steps.length)
    (h3 : a0 = Δ ^ 8 * (Rel.batch (S := shape T z) L.rel s () t.2 (fun k => Gf.ofWord (out g (.weight t.1.1 (F.con k)) 0 128))
      (point F (fun i => Δ⁻¹ * cl i) fun i => Δ⁻¹ * cl (F.ℓ + 8 + i)) * Δ) +
      ∑ k : Fin 8, (Δ ^ k.val * cl (F.ℓ + k) + Gf.ofWord (F.item y 4 k) * Δ ^ (k.val + 1)))
    (h4 : d4 = out g (.third t.1.1 (a0.word :: (p.coefficients.val.map fe).map Gf.word)) 0 256) :
    val g ((F.ops 0).verify s π) = decide (out g (.last d4 p.counter.val) 0 128 = p.challenge.val ∧
      out g (.last d4 p.counter.val) 128 128 % 512 = 0) := by
  have hi : p.challenge.val / 2 ^ 121 < 128 := Nat.div_lt_of_lt_mul p.challenge.hBounds
  have : p.counter.val < 2 ^ 32 := p.counter.hBounds
  have ctr : π.later.ctr.val = 128 * p.counter.val + p.challenge.val / 2 ^ 121 := by
    rw [hπ.later]; exact Nat.mod_eq_of_lt (by omega)
  have rp : val g (F.chain.replay s (wd p.salt) f (tagsOf F cl) π.later) = (d4, 0) := by
    rw [replay_val F s _ _ cl π.later (F.message y) (by rw [hπ.later]) (by rw [hπ.later]; exact fun _ => rfl), hπ.later]
    dsimp only
    rw [← h1, ← hΔ, words_range _ (fun i => Gf.ofWord (F.item y 2 i)) fun _ => rfl,
      words_range _ (fun i => lineOf g d1 (F.ℓ + 8 + pads z) cl i + Gf.ofWord (F.item y 2 i) * Δ) fun _ => rfl,
      ← map_fe hp.slopes, words_range _ (fun i => Gf.ofWord (F.item y 4 i)) fun _ => rfl, ← map_fe hp.coefficients, funext (message_eq y),
      ← map_fe hp.messages, ← h2, ← ht, h4, h3]
    refine congrArg (fun u : K => (out g (.third _ (u.word :: _)) 0 256, (0 : K))) (congrArg₂ (· + ·) ?_ rfl)
    rw [mul_comm _ Δ, ← mul_assoc, ← pow_succ, homog, if_neg Δ0]
    refine congrArg (fun u => Δ ^ 9 * Rel.batch (S := shape T z) L.rel s () t.2 _ u) (funext fun k => ?_)
    rcases k with (k | k) | k
    exacts [k.elim, rfl, rfl]
  have v : val g ((F.ops 0).verify s π) = decide (π.later.c ≠ 0 ∧ val g (F.chain.last (d4, 0) π.later.ctr) = some π.later.c) := by
    simp only [Ops.verify, val_bind, val_pure, hπ.sent, rc, Chain.accepts, rp]
    exact decide_eq_decide.2 .rfl
  have c0 : (bits spotNo p.challenge.val : G.Chal) ≠ 0 := fun e => Δ0 (by rw [hΔ, e, map_zero])
  rw [v, last_val, ctr, show (128 * p.counter.val + p.challenge.val / 2 ^ 121) / 128 = p.counter.val by omega,
    show (128 * p.counter.val + p.challenge.val / 2 ^ 121) % 128 = p.challenge.val / 2 ^ 121 by omega, hπ.later]
  refine decide_eq_decide.2 ⟨fun ⟨_, k⟩ => ?_, fun ⟨k, k'⟩ => ⟨c0, by dsimp only; rw [k, if_pos ⟨k', rfl⟩]⟩⟩
  dsimp only at k
  split_ifs at k with u
  have := (chal_eq ..).1 (Option.some.inj k)
  exact ⟨by omega, u.1⟩

theorem verify_spec [X : Ext] (hX : Computes X g) (hc : 2 ^ 25 ≤ cap) (hF : Numbered g F N) {I : vole.Relation Q U128} {x : Q} {s}
    (hI : Implements g I fe (fun _ => 0) x F N s) {p b} (hb : b.length = F.length) (hp : Spells F p (Bytes.number b)) :
    vole.verify I x p ⦃ r => (opt r).isSome = val g (F.verify s b) ⦄ := by
  have sm := hF.small hp.shape
  have := hF.nq; have := hF.short; have := hF.few; have := usize_big
  have dec := decode_eq hb hp
  unfold vole.verify Form.verify
  generalize Bytes.number b = y at hp dec
  have ls := (map_range_get (abs := UScalar.val) hp.seeds).1
  have sp := hI.shape
  step with sp as ⟨h, h1, h2⟩
  rw [if_neg (by simp [h1, hp.shape.1]), if_neg (by simp [h2, hp.shape.2])]
  step as ⟨cp, hcp⟩
  simp only [global_simps]
  have len : cp.val.length = (copath (bits spotNo p.challenge.val)).length := by rw [← hcp]; simp [nats]
  split
  · rw [if_neg (fun k => by scalar_tac)] at dec; rw [dec]; exact (WP.spec_ok _).2 rfl
  have short : (copath (bits spotNo p.challenge.val)).length ≤ 106 := by scalar_tac
  step as ⟨rest, hrest, _⟩
  step as ⟨zero, hzero⟩
  rw [hrest, show cp.len.val = _ from len] at hzero
  split
  swap
  · rw [if_neg (fun k => ‹¬ zero = true› (hzero.2 k.2))] at dec; rw [dec]; exact (WP.spec_ok _).2 rfl
  rw [if_pos ⟨short, hzero.1 ‹_›⟩] at dec
  obtain ⟨π, dec, hπ⟩ := dec
  rw [dec, Option.elim]
  step as ⟨Δ, hΔ⟩; step as ⟨z0, hz0⟩
  split
  · refine (WP.spec_ok _).2 (verify_zero s π ?_).symm
    rw [hπ.later]; exact lift_inj (by rw [map_zero, ← hΔ]; simpa [hz0] using ‹z0 = true›)
  have Δ0 : fe Δ ≠ 0 := by simpa [hz0] using ‹¬ z0 = true›
  have hcp' : nats cp.deref.val = _ := deref_val cp ▸ hcp
  step with grow_spec hX p.salt cp.deref p.seeds.deref (by simp; omega)
    (fun q m => ((mem_copath _ q).1 (hcp' ▸ m)).2.1) (hcp' ▸ nodup_copath _) (OnPath (bits spotNo p.challenge.val))
    (fun _ => onPath_half _) (fun q u m => ((mem_copath _ q).1 (hcp' ▸ m)).2.2.2 u) as ⟨t, t1, t2, _, t4⟩
  simp only [deref_val, hcp] at t4
  step with expansion_new_spec hX hc p.shape sm p.salt t.deref (by simpa) p.challenge as ⟨x0, x1, x2⟩
  obtain ⟨lh, gh⟩ := map_range_get hp.hidden
  step with correct_spec x2 p.challenge p.hidden_commitments.deref p.corrections.deref (by simpa) (deref_val _ ▸ hp.strings.1)
    (by rw [Form.tape]; omega) as ⟨x3, x4, x5⟩
  simp only [deref_val] at x5
  obtain ⟨cs, c1, c2⟩ := recover_val F (n := (F.tape + 63) / 64) t2 (by omega) π p.challenge.val (by rw [hπ.later]) _ hπ.opening
    (fun q m => t4 q m (.inr ((mem_copath _ q).1 m).2.2.1)) short (F.item y 0) (fun i => item_lt y 0 i) hπ.fix
  obtain ⟨row, x5, c2⟩ : ∃ row, Expanded x3 _ _ _ row ∧ val g ((F.ops 0).recover (wd p.salt) π) = some ((cs, π.fix, π.garbled),
      tags (rowsOf F row) fun e => bits maskNo (out g (.label p.salt.val (prodNo e) (numb F.at' (Shape.label (rowsOf F row) e))) 0
        (masks z)) + form e (bits spotNo p.challenge.val) • π.garbled e) := ⟨_, x5, c2⟩
  step with shares_spec hX hc hF x5 p hp.shape (x4.trans x1) p.garbled _ hp.strings.2 as ⟨sh, hsh⟩
  have e3 : x3.shape.witness_bits.val = F.ℓ ∧ x3.shape.pads.val = pads z := by rw [x4, x1]; exact hp.shape
  step with tags_spec x5 sh.deref (by rw [e3.2, deref_val]; exact hsh) as ⟨tg, htg⟩
  rw [e3.1, e3.2] at htg
  generalize hcol : stack _ _ _ = cl at htg
  have c2 : val g ((F.ops 0).recover (wd p.salt) π) = some ((cs, π.fix, π.garbled), tagsOf F cl) := by
    refine c2.trans (congrArg (fun u => some (_, u)) ?_)
    rw [← hcol, ← tags_rowsOf, hπ.garbled]
    refine congrArg (tags _) (funext fun e => funext fun m => ?_)
    rw [label_rowsOf, form_eq]; rfl
  step with layout_spec hF p.shape hp.shape as ⟨lay, hlay⟩
  simp only [clone_strings, bind_tc_ok]
  step with hI.first ⟨p.salt, lay, x3.commitments, p.corrections, p.garbled⟩ (fun a m => by
    rcases List.mem_append.1 m with m | m
    · have : a.val.length = _ := hp.fix.2 a m; unfold Short; omega
    · have : a.val.length = _ := hp.garbled.2 a m; unfold Short masks at *; omega) as ⟨d1, hd1⟩
  rw [← firstOf_eq F s _ (cs, π.fix, π.garbled) hlay x5.length (fun i j hj => by
      rw [x5.coms i i.2 j hj, c1, index_bits, Nat.mod_eq_of_lt hj, hπ.hidden, gh i i.2]; rfl)
    (by rw [hp.fix.1, hπ.fix, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
        exact List.map_congr_left fun i _ => (numb_item (fills_at F) (item_lt y 0 i)).symm)
    (by rw [hp.garbled.1, hπ.garbled, ← byProduct_eq]
        exact congrArg _ (funext fun e => (numb_item fills_mask (item_lt y 1 _)).symm))] at hd1
  step with line_check_spec hX d1 tg.deref (n := F.ℓ + 8 + pads z) (c := cl) (by rw [deref_val, htg]; congr 2; omega) as ⟨ic, hic⟩
  step with intercepts_spec p.line_slopes Δ ic (map_fe hp.slopes) hic as ⟨ic', hic'⟩
  step with second_hash_spec hX d1 p.line_slopes.deref ic'.deref as ⟨d2, hd2⟩
  step as ⟨w, hw⟩
  step with scaled_spec tg w as ⟨cm, cm1, cm2⟩
  have ltg := (map_range_get htg).1
  step with batch_spec hX hF graded_field hI d2 p.messages.deref (by simpa [nats] using congrArg List.length hp.messages) cm.deref
    (by simp [cm1, ltg, masks]) (by simp) as ⟨d3, bt, hd3, _, hbt⟩
  step as ⟨k0, hk0⟩
  have lc := (map_range_get (map_fe hp.coefficients)).1
  step with horner_spec p p.coefficients tg Δ k0 lc (by rw [hp.shape.1]; omega) as ⟨k1, hk1⟩
  step as ⟨po, hpo⟩
  step with extend_spec' arch.poly.Gf128.Insts.CoreCloneClone (fun _ => rfl) po p.coefficients.deref (by simp [hpo, lc]; omega)
    as ⟨po', hpo'⟩
  step as ⟨nu, hnu⟩
  dsimp only [hash.third, hash.last]
  step with hX.third d3 nu.deref as ⟨d4, hd4⟩
  step with hX.last d4 p.counter as ⟨la, hla⟩
  simp only [deref_val] at hd2 hd3 hbt hd4 hnu hpo'
  rw [verdict_val hp hπ hΔ Δ0 c2 hd1 (hic' ▸ hd2) rfl (a0 := fe k1) (d4 := dig d4) ?_ (by rw [hd4, hnu, hpo', hpo, nats_eq, hd3]; rfl)]
  swap
  · rw [hk1, hk0, hbt, hp.shape.1, point_congr (w' := fun i => (fe Δ)⁻¹ * cl i) (u' := fun i => (fe Δ)⁻¹ * cl (F.ℓ + 8 + i))
      (fun i hi => by rw [cm2, hw, nth_range htg (by omega)]) fun i hi => by rw [cm2, hw, nth_range htg (by omega)]]
    exact congrArg _ (sum_congr rfl fun k _ => by rw [nth_range htg (by omega), nth_range (map_fe hp.coefficients) k.2])
  have l : la.val = [la.val[0], la.val[1]] :=
    List.ext_getElem (by simp) fun | 0, _, _ => rfl | 1, _, _ => rfl | n + 2, h, _ => by simp at h
  rw [l] at hla
  simp only [nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hla
  rw [← hla.1, ← hla.2]
  step as ⟨i3, hi3⟩
  split
  · step as ⟨i4, hi4⟩; step as ⟨b2, hb2⟩
    have e : la.val[0].val = p.challenge.val := by rw [← ‹i3 = p.challenge›, hi3]
    split <;> refine (WP.spec_ok _).2 ?_
    · exact (decide_eq_true ⟨e, hi4 ▸ hb2.1 ‹_›⟩).symm
    · exact (decide_eq_false fun k => ‹¬ b2 = true› (hb2.2 (hi4 ▸ k.2))).symm
  · exact (WP.spec_ok _).2 (decide_eq_false fun k => ‹¬ i3 = p.challenge› (hi3 ▸ UScalar.eq_of_val_eq k.1)).symm
end VrfRefine.Rotatable
