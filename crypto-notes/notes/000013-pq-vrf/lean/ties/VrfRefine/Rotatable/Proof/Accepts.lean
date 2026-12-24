import VrfRefine.Rotatable.Proof.RoundTrip
import VrfRefine.Rotatable.Proof.Model
import Vrf.Transparency.Proof.BytesField
import Vrf.Transparency.Proof.BytesKeys
import Vrf.Vole.Complete.Main
/-! # The model accepts its proofs, and on some tables it gives one -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Classical Vrf.Vole.Gadget
variable {cap : ℕ} {g : Table cap} {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z} (F : Form cap L)

theorem correct (co) : (F.ops co).T.Correct (Vrf.Vole.Fits G (heap 2, heap 3) 106) :=
  wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_map _ (noDraw_map _ (noDraw_call _))
theorem count_copath (c : G.Chal) : (heap 2).count (fun x => x.2 = part c x.1) + (heap 3).count (fun x => x.2 = part c x.1) =
    (copath c).length := by
  rw [← (tops_perm c).length_eq, tops_one, List.length_append, ← count_heap c two_pos (by omega), ← count_heap c (by omega) (by omega)]
  rfl
omit [Fintype T] in
theorem say_shaped (s w u) (l : List K) (i : Fin 2) (h : sizeAt z (l.length - 1) ≤ i) : (L.say s w).2 u l i = 0 := by
  change (z.steps[l.length - 1]?).elim (0 : Fin 2 → K) _ i = 0
  unfold sizeAt at h
  cases e : z.steps[l.length - 1]? with
  | none => rfl
  | some t =>
    rw [e, Option.elim_some] at h
    simp only [Option.elim_some, Pi.add_apply, Lists.pads, dif_neg (not_lt.2 h), add_zero]
    cases t <;> fin_cases i <;> first | rfl | simp [Size.Step.size] at h
/-- A proof is accepted, its opening comes from a tree, and message r answers r + 1 challenges. -/
theorem of_prove {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} {short} (hT : O.T.Correct short)
    (hS : S.Exact) (hR : R.Graded (S.dm + 1)) {x w} (hw : R.Holds x w) {g π} (h : val g (O.prove x w) = some π) :
    val g (O.verify x.1 π) = true ∧ (∃ σ a δ, val g (O.T.reveal σ a δ π.later.c) = some π.opening) ∧
      (∃ u c, π.later.m1 = x.2.2 u [c]) ∧ ∀ r, ∃ u l, π.later.msgs r = x.2.2 u l ∧ l.length = r + 2 := by
  simp only [Ops.prove_eq, val_bind, val_map, Option.map_eq_some_iff] at h
  obtain ⟨y, hy, rfl⟩ := h
  refine ⟨Ops.val_verify g hT hS hR hw _ _ hy, ?_⟩
  simp only [Ops.draft, Chain.talk, val_bind, val_pure]
  refine ⟨⟨_, _, _, (Ops.val_search g O hy).2.2⟩, ⟨_, _, rfl⟩, fun r => ⟨_, _, rfl, ?_⟩⟩
  rw [List.length_drop, List.length_map, (Chain.rounds_drop ..).1, List.length_singleton]; omega
theorem accepts (hF : F.ℓ % 8 = 0) (hR : L.rel.Graded 9) {s w co b} (hw : L.True s (Lists.inK K (Sum.elim 0 w)))
    (h : val g (F.prove co s w) = some b) : val g (F.verify s b) = true := by
  rw [Form.prove, val_map, Option.map_eq_some_iff] at h
  obtain ⟨π, h, rfl⟩ := h
  obtain ⟨ok, ⟨σ, a, δ, ho⟩, ⟨u, c, m1⟩, ms⟩ :=
    of_prove (correct F co) (Crt.exact_sets (11, 121) (by decide)).1 hR (L.complete s _ hw) h
  have fits := ((correct F co).some g _ _ _ _).1 (Option.isSome_of_eq_some ho)
  rw [Vrf.Vole.Fits, count_copath] at fits
  have len : List.length π.opening = (copath π.later.c).length := by
    simp only [wholeTree, val_ite, val_bind, val_pure] at ho
    split at ho
    · cases ho
    · rw [← Option.some.inj ho, List.length_append, Tr.length_reveal, Tr.length_reveal, count_copath]
  have tail (m : Fin 2 → K) (f : Fin z.steps.length → Fin 2 → K) (t) :
      (m :: List.ofFn f).getD (t + 1) 0 = if h : t < z.steps.length then f ⟨t, h⟩ else 0 := by
    rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; split <;> rfl
  rw [Form.verify, decode_encode F hF π len fits fun t i hi => ?_]
  · exact ok
  rcases t with _ | t
  · exact (congrFun m1 i).trans (say_shaped _ _ _ _ i hi)
  · by_cases lt : t < z.steps.length
    · obtain ⟨u, l, e, hl⟩ := ms ⟨t, lt⟩
      exact (congrFun (((tail _ _ t).trans (dif_pos lt)).trans e) i).trans (say_shaped _ _ _ l i (hi.trans_eq' (congrArg _ (congrArg (· - 1) hl).symm)))
    · exact congrFun ((tail _ _ t).trans (dif_neg lt)) i
/-- The challenge 1 hides eleven leaves in a row. -/
theorem copath_one : (copath (bits spotNo 1)).length ≤ 44 := by
  have : copath (bits spotNo 1) ⊆ ((List.range' 22529 11).flatMap fun n => (List.range' 1 14).flatMap fun k =>
      [2 * (n / 2 ^ k), 2 * (n / 2 ^ k) + 1]).dedup := fun q m => by
    obtain ⟨lo, hi, ⟨i, k, e⟩, -⟩ := (mem_copath _ q).1 m
    have r : 22529 ≤ leafNode i (index (part (bits spotNo 1 : G.Chal) i)) ∧ leafNode i (index (part (bits spotNo 1 : G.Chal) i)) < 22540 := by
      rw [index_part]; clear e; revert i; decide
    generalize leafNode _ _ = n at e r
    simp only [List.mem_dedup, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨n, r, k, ⟨Nat.pos_of_ne_zero fun k0 => ?_, lt_of_not_ge fun big => ?_⟩, by omega⟩
    · rw [k0, pow_zero] at e; omega
    · rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right two_pos big))] at e; omega
  exact (List.subperm_of_subset ((List.nodup_range' ..).filter _) this).length_le.trans (by decide +kernel)
/-- If every answer is 1, the first counter passes. -/
theorem returns_by (hg : ∀ z, (g z).val = 1) (co x w) : (val g (Option.map F.encode <$> (F.ops co).prove x w)).isSome := by
  rw [val_map, Option.isSome_map, Option.isSome_iff_ne_none]
  intro h
  simp only [Ops.prove_eq, val_bind, val_map, Option.map_eq_none_iff] at h
  refine (Ops.stuck_of_none (correct F co) h ⟨0, by positivity⟩ (List.mem_finRange _) (bits spotNo 1) ?_).elim (fun e => ?_) fun n => n ?_
  · simp only [val_map, val_H, out, hg]; exact if_pos (by decide)
  · exact absurd ((chal_zero 1).1 e) (by decide)
  · rw [Vrf.Vole.Fits, count_copath]; exact copath_one.trans (by omega)
theorem returns (hg : ∀ z, (g z).val = 1) (co s w) : (val g (F.prove co s w)).isSome := returns_by F hg ..

theorem graded {long : Bool} {κ N R W : Type} [Fintype κ] [Fintype N] [Fintype W] {z : Size}
    (A : Task Pub F320 F320 (keys long).J κ N R W z) : (A.lists (keys long)).rel.Graded 9 := by
  have e := keysExact long
  refine ((A.lists (keys long)).quadratic fun j w v => e.degBit j.2 (Task.keyPart _ w j.1) (Task.keyPart _ v j.1)).2 9 (by omega)
    (fun _ => nofun) fun s n w v => ?_
  rcases n with a | ⟨i, n⟩ | ⟨a, n⟩
  · have : Sumcheck.IsPoly 1 fun t => (w + t • v) (.inr a) := by
      simpa [mul_comm] using (Sumcheck.IsPoly.const 1 (w (.inr a))).add (Sumcheck.IsPoly.id.smul (v (.inr a)))
    exact Sumcheck.IsPoly.mono ((this.mul this).add (this.mono one_le_two)) (by omega)
  · exact e.degKey _ n (Task.keyPart _ w i) (Task.keyPart _ v i)
  · exact e.degCheck _ _ n (Sum.elim (Task.keyPart _ w _) (Task.midPart _ w a)) (Sum.elim (Task.keyPart _ v _) (Task.midPart _ v a))
variable {long : Bool} {k : Key long × Pub} (hk : (keys long).opens k.2 k.1)
theorem whole_bytes (a n : ℕ) : (a * stringBits long + n * 320) % 8 = 0 := by
  cases long <;> simp only [stringBits, keyBits, Bool.toNat_false, Bool.toNat_true] <;> omega
theorem shard_accepts (h : Builds long) {e} (s : Shard e) (k : Bool → Key long) (hk : ∀ b, (keys long).opens (cond b s.even s.odd) (k b))
    (rel : ∀ i, (s.rows i).2 = Nets.E (k true) ((remask s.odd s.even).1 * Nets.E (k false) (s.rows i).1 + (remask s.odd s.even).2))
    {w} (hw : ∀ b a, w (.inl (b, a)) = (keys long).fill (cond b s.even s.odd) (k b) a) {co π}
    (hπ : val g ((shard h e).prove co s w) = some π) : val g ((shard h e).verify s π) = true := by
  have := ((Task.faithful _ (keysExact long) : ((check h).task F320 F320 (order e) (fun (s : Shard e) b => cond b s.even s.odd)
    (fun s => remask s.odd s.even) Shard.rows).Faithful (keys long)).1 s k ⟨hk, nofun, fun i => (h.spec _ k _).2 (rel i)⟩).1
  refine accepts (shard h e) (whole_bytes 2 0) (graded _) ?_ hπ
  convert this using 3
  funext x; rcases x with ⟨b, a⟩ | ⟨a, _⟩; exacts [hw b a, a.elim]
include hk
theorem lookup_accepts {n : ℕ} (b : Bool) (s : Fin n → F320 × F320) (hs : ∀ i, (keys long).label k.1 k.2 (s i).1 = (s i).2) {co π}
    (h : val g ((lookup long n b).prove co (k.2, s) ((direct ..).fill (keys long) (k.2, s) fun _ => k.1)) = some π) :
    val g ((lookup long n b).verify (k.2, s) π) = true :=
  accepts (lookup long n b) (whole_bytes 1 n) (graded _) (((direct Pub F320 F320 (keys long).J n).faithful (keysExact long)).1
    (k.2, s) (fun _ => k.1) ⟨fun _ => hk, hs, fun _ _ => nofun⟩).1 h
theorem key_accepts {co π} (h : val g (proveKey k co) = some π) : val g (verifyKey long k.2 π) = true :=
  lookup_accepts hk true _ (·.elim0) h
theorem labels_accept {n : ℕ} {x : Fin n → Bytes} {co π} (h : val g (proveLabels k x co) = some π) :
    val g (verifyLabels long k.2 x π) = some fun i => val g (eval k (x i)) := by
  simp only [proveLabels, val_bind, val_map, val_each] at h
  split at h
  swap; · cases h
  obtain ⟨π, h', rfl⟩ := Option.map_eq_some_iff.1 h
  clear h
  have ok := lookup_accepts hk false _ (fun _ => rfl) h'
  generalize hs : List.ofFn _ = l
  have part : ∀ (l : List (F320 × F320)) (i : ℕ) (hi : i ≤ l.length), ((l.flatMap fun a => le 40 (num320 a.2)) ++ π).drop (40 * i) =
      ((l.drop i).flatMap fun a => le 40 (num320 a.2)) ++ π := fun l i hi => by
    conv_lhs => rw [← List.take_append_drop i l, List.flatMap_append, List.append_assoc]
    exact List.drop_left' (by simp [List.length_flatMap, hi, mul_comm])
  have hl : l.length = n := by simp [← hs]
  have y (i : Fin n) : el (number ((((l.flatMap fun a => le 40 (num320 a.2)) ++ π).drop (40 * i)).take 40)) =
      (keys long).label k.1 k.2 (val g (input (x i))) := by
    rw [part l i (by omega), List.drop_eq_getElem_cons (by omega), List.flatMap_cons, List.append_assoc, List.take_left' (le_length ..),
      number_le, el_mod, el_num320]
    simp [← hs]
  simp only [verifyLabels, val_bind, val_each, val_pure, y, eval, val_map]
  rw [part l n hl.ge, List.drop_of_length_le hl.le]
  exact if_pos ⟨ok, ‹_›⟩
theorem rotation_accepts (h : Builds long) {k' : Key long × Pub} (hk' : (keys long).opens k'.2 k'.1) {y : List F320}
    (row : k.2.odd ≠ k'.2.odd → ∀ y, if k.2.odd then relabel k k' y = Nets.E k'.1 ((remask k.2 k'.2).1 * Nets.E k.1 y + (remask k.2 k'.2).2)
      else y = Nets.E k.1 ((remask k'.2 k.2).1 * Nets.E k'.1 (relabel k k' y) + (remask k'.2 k.2).2)) {co π}
    (hπ : val g (proveRotation h k k' y (y.map (relabel k k')) co) = some π) :
    val g (verifyRotation h k.2 k'.2 y (y.map (relabel k k')) π) = true := by
  simp only [proveRotation, verifyRotation, sized] at hπ ⊢
  split at hπ
  swap; · cases hπ
  rename_i c
  rw [if_pos c]
  obtain ⟨ne, -, ly, -⟩ := c
  generalize y.length.log2 - 15 = e at hπ ly ⊢
  have at' (i : Fin (2 ^ (15 + e))) : (y.map (relabel k k'))[i.val]! = relabel k k' y[i.val]! := by simp [ly]
  simp only [at', rotate] at hπ ⊢
  have := row ne
  cases e' : k.2.odd <;> simp only [e', if_true, if_false, Bool.false_eq_true] at hπ this ⊢
  · refine shard_accepts h _ (cond · k.1 k'.1) (fun b => ?_) (fun i => by dsimp only [cond]; exact this _) (fun b a => ?_) hπ <;> cases b
    exacts [hk', hk, rfl, rfl]
  · refine shard_accepts h _ (cond · k'.1 k.1) (fun b => ?_) (fun i => by dsimp only [cond]; exact this _) (fun b a => ?_) hπ <;> cases b
    exacts [hk, hk', rfl, rfl]
end VrfRefine.Rotatable
