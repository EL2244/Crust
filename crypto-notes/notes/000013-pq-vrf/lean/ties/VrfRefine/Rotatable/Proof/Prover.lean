import VrfRefine.Rotatable.Proof.ProverNew
import VrfRefine.Rotatable.Proof.ProverLoops
/-! # The prover computes the model's proof -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust Finset Vrf.Vole.Gadget Vrf.Vole.Shape Classical
variable {cap : ℕ} {g : Table cap} {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z}
variable {F : Form cap L} {N : ℕ} {Q : Type}
attribute [local irreducible] copath

/-- The elements sent are the padded messages of the rule a, at the challenges that they bring. -/
def Says (g : Table cap) (a : Unit × ((z.Pad → K) → List K → Fin 2 → K)) (h : ℕ) (u : ℕ → K) (sent : List K) : Prop :=
  sent.length = pads z ∧ ∀ j ≤ z.steps.length, msgAt z sent j = a.2 (fun a => u (padNo a)) ((talk g z h (msgAt z sent) j).2.map Prod.fst)
theorem after_val [IsEmpty L.NQ] {co s say δ top f u t h} {m : ℕ → Fin 2 → K} (hh : h = out g (.second (firstOf F g s (co 0) f)
      (words fun r : Fin 4 => lineOf g (firstOf F g s (co 0) f) (F.ℓ + 8 + pads z) u r)
      (words fun r : Fin 4 => lineOf g (firstOf F g s (co 0) f) (F.ℓ + 8 + pads z) t r)) 0 256)
    (hm : ∀ j ≤ z.steps.length, m j = say ((talk g z h m j).2.map Prod.fst)) {A : ℕ → K}
    (hA : Rel.coeffA (Rel.batch (S := shape T z) L.rel s () (talk g z h m z.steps.length).2 fun k =>
      Gf.ofWord (out g (.weight (talk g z h m z.steps.length).1.1 (F.con k)) 0 128)) (tagsOf F u) (tagsOf F t) = A) {e}
    (he : e = out g (.third (talk g z h m z.steps.length).1.1 ((A 0).word :: words fun k : Fin 8 => A (k + 1))) 0 256) :
    val g (after (F.ops co) s () say δ (co 0) (co 0) top f (tagsOf F u) (tagsOf F t)) =
      ((List.finRange _).findSome? (tried (F.ops co) g (e, 0) ((F.ops co).T.reveal (co 0) top δ))).map fun y =>
      ⟨co 0, f.2.1, f.2.2, y.2.2, fun i => f.1 i (part y.2.1 i), (), fun r => lineOf g (firstOf F g s (co 0) f) (F.ℓ + 8 + pads z) u r,
        m 0, fun r => m (r + 1), fun k => A (k + 1), y.2.1, y.1⟩ := by
  refine after_of (O := F.ops co) (first_val F s _ f) (one_val F _) (funext (lines_tagsOf F _ u _)) (funext (lines_tagsOf F _ t _))
    (hm 0 (by omega)).symm (hh ▸ second_val F _ _ _ m)
    (val_rounds F h m z.steps.length 0 (fun _ => say) (zero_add _) fun r => (hm _ (by omega)).symm) (funext fun r => ?_) (chi_val F _) hA
    (he ▸ third_val F _ _ _)
  have : r.val < z.steps.length := r.2
  have e := talk_drop (g := g) (z := z) h m (r + 1) (z.steps.length - 1 - r)
  rw [show r.val + 1 + (z.steps.length - 1 - r) = z.steps.length by omega] at e
  rw [hm _ this, ← e]; exact congrArg say List.map_drop.symm
omit [Fintype W] in
theorem coeffA_eq {φ : _ → K} {u t c : ℕ → K} (h : ∀ τ : K, φ ((tagsOf F u).1 + τ • (tagsOf F t).1) = ∑ i ∈ range 10, c i * τ ^ i) (k : ℕ) :
    Rel.coeffA (S := shape T z) φ (tagsOf F u) (tagsOf F t) k = c (9 - k) +
      ∑ m ∈ range 8, ((if m = k then t (F.ℓ + m) else 0) + if m + 1 = k then u (F.ℓ + m) else 0) := by
  rw [← Fin.sum_univ_eq_sum_range, ← along_eq (by rw [Gf.card]; norm_num) c h (show 9 - k < 10 by omega)]; rfl
theorem encode_spells {co} (π : Proof (F.ops co)) (p : vole.proof.Proof) (e : p.shape.witness_bits.val = F.ℓ ∧ p.shape.pads.val = pads z)
    (h0 : p.corrections.val.map (num ·.val) = (List.ofFn fun i : Fin 11 => numb F.at' (π.fix.1 ⟨i, trivial⟩)) ∧
      ∀ s ∈ p.corrections.val, Sized F.ℓ s.val)
    (h1 : p.garbled.val.map (num ·.val) = (byProduct fun e => numb maskNo (π.garbled e)) ∧ ∀ s ∈ p.garbled.val, Sized (masks z) s.val)
    (h2 : nats p.line_slopes.val = words π.later.α) (h3 : p.messages.val.length = pads z ∧ π.later.m1 = msgAt z (p.messages.val.map fe) 0 ∧
      π.later.msgs = fun r => msgAt z (p.messages.val.map fe) (r.val + 1))
    (h4 : nats p.coefficients.val = words π.later.a) (f : ℕ → Word 128) (hc : π.later.c = bits spotNo p.challenge.val)
    (short : (copath π.later.c).length ≤ 106) (ho : π.opening = (tops π.later.c 1).map f)
    (h5 : nats p.seeds.val = (List.range 106).map (((copath π.later.c).map fun q => (f q).val).getD · 0))
    (h6 : p.hidden_commitments.val.map dig = List.ofFn fun i : Fin 11 => (π.hidden i).val) (h7 : p.salt.val = π.sent.val)
    (h8 : π.later.ctr.val = 128 * p.counter.val + p.challenge.val / 2 ^ 121) : ∃ x, Spells F p x ∧ F.encode π = Bytes.le F.length x := by
  have hi : p.challenge.val / 2 ^ 121 < 128 := Nat.div_lt_of_lt_mul p.challenge.hBounds
  refine ⟨_, spells_join F p e ⟨by simpa using congrArg List.length h0.1, fun s m => ⟨h0.2 s m, ?_⟩⟩
    ⟨(List.length_map _).symm.trans ((congrArg List.length h1.1).trans (List.length_ofFn.trans products_eq)), fun s m => ⟨h1.2 s m, ?_⟩⟩
    (by simpa [Bytes.words] using congrArg List.length h2) h3.1 (by simpa [Bytes.words] using congrArg List.length h4) _
    (by rwa [List.length_map])
    (fun y m => ?_) h5 (by simpa using congrArg List.length h6), ?_⟩
  · obtain ⟨i, e⟩ := List.mem_ofFn.1 (h0.1 ▸ List.mem_map_of_mem (f := fun s : alloc.vec.Vec U64 => num s.val) m)
    exact e ▸ (fills_at F).numb_lt _
  · obtain ⟨i, e⟩ := List.mem_ofFn.1 (show _ ∈ List.ofFn _ from h1.1 ▸ List.mem_map_of_mem (f := fun s : alloc.vec.Vec U64 => num s.val) m)
    exact e ▸ fills_mask.numb_lt _
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 m; exact (f q).2
  have e3 : ((π.later.m1 :: List.ofFn π.later.msgs).zipIdx.flatMap fun m => sent z m.2 m.1) = nats p.messages.val := by
    rw [h3.2.1, h3.2.2, nats_eq, ← sent_msgAt _ ((List.length_map _).trans h3.1)]; exact zip_flat _ _ (sent z)
  have e5 : ((copath π.later.c).map fun q => (π.opening.getD ((tops π.later.c 1).idxOf q) 0).val) =
      (copath π.later.c).map fun q => (f q).val := List.map_congr_left fun q m => by
    have := List.idxOf_lt_length_of_mem ((tops_perm _).mem_iff.2 m)
    rw [ho, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, List.getElem_idxOf]
  have e7 : numb spotNo π.later.c + 2 ^ 121 * (π.later.ctr.val % 128) = p.challenge.val := by
    rw [hc, numb_bits spotNo_injective spotNo_onto spotNo_lt, h8]; omega
  rw [h0.1, h1.1, h2, ← e3, h4, ← e5, h6, ← e7, h7, show p.counter.val = π.later.ctr.val / 128 by omega]
  rfl
/-- If r holds a proof, it spells some number. -/
def Spelt (F : Form cap L) (r : core.result.Result vole.proof.Proof error.Error) : Prop := ∀ p, r = .Ok p → ∃ x, Spells F p x
theorem written_spec (hF : Numbered g F N) {co} {π : Proof (F.ops co)} {p} (h : ∃ x, Spells F p x ∧ F.encode π = Bytes.le F.length x) :
    Spelt F (.Ok p) ∧ written vole.proof.Proof.to_bytes (.Ok p) ⦃ r => r = some (F.encode π) ⦄ := by
  obtain ⟨y, y1, y2⟩ := h
  refine ⟨fun _ e => ⟨y, by cases e; exact y1⟩, ?_⟩
  obtain ⟨b, e, hb⟩ := WP.spec_imp_exists (to_bytes_spec hF y1)
  simp only [written, opt, Option.elim, e, y2, ← hb]
  exact WP.exists_imp_spec ⟨_, (map_eq_pure_bind ..).trans (bind_tc_ok ..), rfl⟩
theorem finish_spec [X : Ext] (hX : Computes X g) (_ : 2 ^ 25 ≤ cap) (hF : Numbered g F N) {I : vole.Relation Q vole.ring.Polynomial}
    {x : Q} {s} (hI : ∀ t, Implements g I (polyVal t) polyDeg x F N s) {v co P} (hP : Started g F s v co P)
    (m : alloc.vec.Vec U128) {a : L.rel.Say} (hm : Says (z := z) g a (dig P.second) (fun i => fe P.values.val[F.ℓ + 8 + i]!) (m.val.map fe)) :
    vole.Prover.finish I P x m ⦃ r => Spelt F r ∧ written vole.proof.Proof.to_bytes r
      ⦃ r => r = val g (Option.map F.encode <$> (F.ops co).prove (s, a) (Sum.elim 0 v)) ⦄ ⦄ := by
  obtain ⟨top, f, u, t, hP⟩ := hP
  have := hF.nq; have := hF.short; have := hF.few; have := usize_big
  obtain ⟨lm, hm⟩ := hm
  rw [List.length_map] at lm
  rw [show (fun a : z.Pad => fe P.values.val[F.ℓ + 8 + padNo a]!) = fun a => u (F.ℓ + 8 + padNo a) from
    funext fun a => (map_range_get hP.values).2 _ (by have := (fills_pad z).lt a; omega)] at hm
  unfold vole.Prover.finish
  have sp := (hI 0).shape
  step with sp as ⟨h, h1, h2⟩
  step with lines_spec _ _ hP.values hP.tags as ⟨ls, l1, l2, l3⟩
  obtain ⟨⟨d3, bt⟩, eb, hb⟩ := WP.spec_imp_exists (spec_all (ι := K) fun τ => batch_spec hX hF (graded_poly τ) (hI τ) P.second m.deref (by simpa)
    ls.deref (by simp [l1, masks]; omega) (by simpa using l2))
  simp only [deref_val] at hb
  have d := (hb 0).1
  have ha := coeffA_eq (F := F) (u := u) (t := t) (c := fun i => fe bt.coefficients.val[i]!) fun τ => ((hb τ).2.2.trans (congrArg _ (by
    funext k
    rcases k with (k | k) | k
    · cases k
    · exact l3 τ _ (by have := (fills_at F).lt k; omega)
    · exact l3 τ _ (by have := (fills_pad z).lt k; omega)))).symm
  simp only [eb, bind_tc_ok, uncurry_apply_pair, global_simps]
  step with reversed_spec bt as ⟨p0, hp0⟩
  refine WP.spec_bind (blind_spec _ _ hP.values hP.tags h (by omega) p0 hp0) ?_
  rintro ⟨h', p1⟩ ⟨rfl, hp1⟩
  simp only [uncurry_apply_pair]
  simp only [h1, ← ha] at hp1
  step as ⟨nu, hnu⟩
  dsimp only [hash.third]
  step with hX.third d3 nu.deref as ⟨d4, hd4⟩
  generalize hA : Rel.coeffA _ _ _ = A at hp1
  have model := (hP.model _).trans (after_val hP.second hm hA (e := dig d4) (by
    rw [hd4, d, deref_val, hnu, deref_val, nats_eq, hp1, words_range _ (fun k => A (k + 1)) fun _ => rfl, List.range_succ_eq_map]
    simp [Function.comp_def]))
  have model : val g (Option.map F.encode <$> (F.ops co).prove (s, a) (Sum.elim 0 v)) = _ := (val_map ..).trans (congrArg (Option.map F.encode) model)
  have tr := tried_val (F := F) hP.tree.2.1 hP.tree.2.2 (Sum.elim 0 v ∘ .inl) (dig d4)
  step with counter_spec hX d4 as ⟨o, ho⟩
  rcases o with _ | ⟨ctr, ch⟩
  · rw [List.findSome?_eq_none_iff.2 fun i _ => (tr i).trans (if_neg fun k => ho _ (by have := i.2; omega) k.1)] at model
    rw [model]; simp [written, opt, Spelt]
  obtain ⟨o1, o2, o3⟩ := ho
  dsimp only at o1 o2 o3
  have hi : ch.val / 2 ^ 121 < 128 := Nat.div_lt_of_lt_mul ch.hBounds
  have : ctr.val < 2 ^ 32 := ctr.hBounds
  obtain ⟨i, e⟩ : ∃ i : Fin (2 ^ 39), i.val = 128 * ctr.val + ch.val / 2 ^ 121 := ⟨⟨_, by omega⟩, rfl⟩
  have e1 : i.val / 128 = ctr.val := by omega
  rw [findSome_first _ i (fun j hj => (tr j).trans (if_neg fun k => by
    have : j.val < i.val := hj
    by_cases c : j.val / 128 = ctr.val
    · have := k.2; rw [c, ← o2] at this; omega
    · exact o3 _ (by omega) k.1)) _ ((tr i).trans (if_pos ⟨e1 ▸ o1, by rw [e1, ← o2]; omega⟩)), e1, ← o2] at model
  have short := o2 ▸ o1.2.2
  step as ⟨cp, hcp⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU128 0#u128 106#usize rfl as ⟨s0, hs0, _⟩
  step with opened_spec P.tree hP.tree.1 cp (by rw [← hcp] at short; simpa using short) (fun q => (seedsOf P.tree.val q).getD default)
    (fun q m => ⟨((mem_copath _ q).1 (hcp ▸ m)).2.1, by
      obtain ⟨a, e⟩ := Option.isSome_iff_exists.1
        ((trees_reveal (T := T) (z := z) hP.tree.2.1 _ hP.tree.2.2 (Sum.elim 0 v ∘ .inl)).2 q (hcp ▸ m))
      simp [e]⟩) s0 hs0 as ⟨s1, hs1⟩
  refine WP.spec_bind (hidden_spec P.first hP.coms.1 ch) ?_
  rintro ⟨f', hd⟩ ⟨rfl, hhd⟩
  simp only [uncurry_apply_pair]
  have := (map_range_get hp1).1
  step as ⟨s4, hs4, _⟩
  step with alloc.slice.Slice.to_vec_spec arch.poly.Gf128.Insts.CoreCloneClone s4 (fun x _ => rfl) as ⟨v1, hv1⟩
  rw [model]
  refine written_spec hF (encode_spells _ _ ⟨h1, h2⟩ hP.fix hP.garbled ?_ ⟨lm, rfl, rfl⟩ ?_
    (fun q => (seedsOf P.tree.val q).getD default) rfl short rfl (hcp ▸ hs1) ?_ (congrArg Fin.val hP.salt) e)
  · rw [nats_eq, hP.slopes]; exact (words_range _ _ fun _ => rfl).symm
  · rw [nats_eq, ← slice_val, ← hv1, hs4, List.map_drop, hp1, List.range_succ_eq_map]
    exact Eq.trans (by simp [Function.comp_def]) (words_range _ (fun k => A (k + 1)) fun _ => rfl).symm
  · rw [hhd, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
    exact List.map_congr_left fun i _ => (hP.coms.2 i _ (Nat.mod_lt _ (by omega))).trans (by rw [← index_part, bits_index])
theorem prove_full [X : Ext] (hX : Computes X g) (hc : 2 ^ 25 ≤ cap) (hF : Numbered g F N) {I : vole.Relation Q vole.ring.Polynomial}
    {x : Q} {s} (hI : ∀ t, Implements g I (polyVal t) polyDeg x F N s) (hz : z.steps = []) (w : Slice U64) (v : Bits T)
    (hw : Sized F.ℓ w.val ∧ num w.val = numb F.at' v) (c : Slice U128) (co : ℕ → Word 128)
    (hco : nats c.val = (List.range 14).map fun i => (co i).val) :
    vole.prove I x w c ⦃ r => Spelt F r ∧ written vole.proof.Proof.to_bytes r ⦃ r => r = val g (F.prove co s v) ⦄ ⦄ := by
  have p : pads z = 0 := by simp [pads, hz]
  unfold vole.prove
  refine WP.spec_bind (prover_new_spec hX hc hF hI w v hw c co (by rwa [p])) fun P hP => finish_spec hX hc hF hI hP _ (a := L.say s (Sum.elim 0 v))
    ⟨by simp [p], fun j _ => ?_⟩
  funext i
  simp [msgAt, Lists.say, hz]; rfl
theorem prove_spec [X : Ext] (hX : Computes X g) (hc : 2 ^ 25 ≤ cap) (hF : Numbered g F N) {I : vole.Relation Q vole.ring.Polynomial}
    {x : Q} {s} (hI : ∀ t, Implements g I (polyVal t) polyDeg x F N s) (hz : z.steps = []) (w : Slice U64) (v : Bits T)
    (hw : Sized F.ℓ w.val ∧ num w.val = numb F.at' v) (c : Slice U128) (co : ℕ → Word 128)
    (hco : nats c.val = (List.range 14).map fun i => (co i).val) :
    (do let r ← vole.prove I x w c; written vole.proof.Proof.to_bytes r) ⦃ r => r = val g (F.prove co s v) ⦄ :=
  WP.spec_bind (prove_full hX hc hF hI hz w v hw c co hco) fun _ h => h.2
end VrfRefine.Rotatable
