import VrfRefine.Rotatable.Proof.Encoding
import VrfRefine.Rotatable.Proof.Places
import VrfRefine.Rotatable.Proof.TreeModel
/-! # Decoding undoes encoding -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Classical
variable {cap : ℕ} {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z} (F : Form cap L)

theorem join_lt (lay : List (ℕ × ℕ)) (fields : List (List ℕ)) (h : fields.length = lay.length)
    (fit : ∀ n < lay.length, fields[n]!.length ≤ lay[n]!.2 ∧ ∀ y ∈ fields[n]!, y < 2 ^ lay[n]!.1) :
    (lay.zip fields).foldr (fun y rest => Nat.ofDigits (2 ^ y.1.1) y.2 + 2 ^ (y.1.1 * y.1.2) * rest) 0 <
      2 ^ (lay.map fun x => x.1 * x.2).sum := by
  induction lay generalizing fields with
  | nil => simp
  | cons y lay ih =>
    obtain _ | ⟨l, fields⟩ := fields
    · simp at h
    obtain ⟨f1, f2⟩ : l.length ≤ y.2 ∧ ∀ x ∈ l, x < 2 ^ y.1 := fit 0 (by simp)
    have lt := (ofDigits_lt l f2).trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ f1))
    have := Nat.mul_le_mul_left (2 ^ (y.1 * y.2))
      (ih fields (by simpa using h) fun k hk => by simpa using fit (k + 1) (by simpa using hk))
    rw [List.zip_cons_cons, List.foldr_cons, List.map_cons, List.sum_cons, pow_add]
    rw [Nat.succ_eq_add_one, mul_add, mul_one] at this
    exact (Nat.add_lt_add_right lt _).trans_le ((add_comm ..).trans_le this)
theorem getD_flatten (l : List (List ℕ)) (t i : ℕ) (h : i < (l.getD t []).length) :
    l.flatten.getD (((l.take t).map List.length).sum + i) 0 = (l.getD t []).getD i 0 := by
  induction l generalizing t with
  | nil => simp at h
  | cons a l ih =>
    cases t with
    | zero => simp only [List.getD_cons_zero] at h; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    | succ t =>
      simp only [List.getD_cons_succ] at h
      rw [List.getD_cons_succ, ← ih t h]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, add_assoc]
/-- The number of elements that are sent of message t. -/
def sizeAt (z : Size) (t : ℕ) : ℕ := (z.steps[t]?).elim 0 (·.size)
theorem sizeAt_le (t : ℕ) : sizeAt z t ≤ 2 := by
  unfold sizeAt; rcases z.steps[t]? with _ | s
  · simp
  · cases s <;> simp [Size.Step.size]
theorem sent_length (t m) : (sent z t m).length = sizeAt z t := by
  simpa [sent, sizeAt] using sizeAt_le t
section
variable {ms : List (Fin 2 → K)} (hl : ms.length = z.steps.length + 1)
include hl
theorem sent_lengths : (ms.zipIdx.map fun m => sent z m.2 m.1).map List.length = z.steps.map (·.size) ++ [0] := by
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_zipIdx, sent_length, sizeAt, zero_add, List.getElem_append, List.length_map]
  split
  · next h => rw [List.getElem?_eq_getElem h]; rfl
  · next h => rw [List.getElem?_eq_none (by omega)]; simp
theorem sent_total : (ms.zipIdx.flatMap fun m => sent z m.2 m.1).length = pads z := by
  rw [List.flatMap_def, List.length_flatten, sent_lengths hl]; simp [pads]
theorem sent_getD {t : ℕ} {s} (e : z.steps[t]? = some s) (i : Fin 2) (h : i.val < s.size) :
    (ms.zipIdx.flatMap fun m => sent z m.2 m.1).getD (padNo ⟨s, i, h⟩) 0 = (ms.getD t 0 i).word := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  have g : (ms.zipIdx.map fun m => sent z m.2 m.1).getD t [] = sent z t (ms.getD t 0) := by
    simp [List.getD_eq_getElem?_getD, show t < ms.length by omega]
  have := getD_flatten (ms.zipIdx.map fun m => sent z m.2 m.1) t i (by rw [g, sent_length, sizeAt, e]; exact h)
  rw [List.map_take, sent_lengths hl, List.take_append_of_le_length (by simp; omega), ← List.map_take, g] at this
  rw [padNo, (nodup_steps z).idxOf_getElem, List.flatMap_def]
  refine this.trans ?_
  simp only [sent, e, Option.elim_some, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, if_pos h,
    List.getElem?_ofFn, dif_pos i.2, Option.map_some, Option.getD_some]
end
/-- The same proof, for the verifier. -/
def recast {co} (π : Proof (F.ops co)) : Proof (F.ops 0) := ⟨π.sent, π.fix, π.garbled, π.opening, π.hidden, π.later⟩
theorem word_self {n : ℕ} (x : Word n) : word n x.val = x := Fin.ext (Nat.mod_eq_of_lt x.2)
theorem getD_ofFn {n : ℕ} {l : List ℕ} {f : Fin n → ℕ} (e : l = List.ofFn f) (i : Fin n) : l.getD i 0 = f i := by
  simp [e, List.getD_eq_getElem?_getD]
section
variable (σ : Word 128) (fix : (shape T z).Fix) (garbled : G.E → Bits (shape T z).Mask) (o : List (Word 128)) (hid : Fin 11 → Word 256)
  (α : Fin 4 → K) (ms : List (Fin 2 → K)) (a : Fin 8 → K) (c : G.Chal) (ctr : Word 39)
/-- The fields that Form.encode joins. -/
def fieldsOf : List (List ℕ) := [List.ofFn fun i : Fin 11 => numb F.at' (fix.1 ⟨i, trivial⟩),
  byProduct fun e => numb maskNo (garbled e), words α, ms.zipIdx.flatMap fun m => sent z m.2 m.1, words a,
  (copath c).map fun p => (o.getD ((tops c 1).idxOf p) 0).val, List.ofFn fun i : Fin 11 => (hid i).val,
  [numb spotNo c + 2 ^ 121 * (ctr % 128), σ.val], [ctr / 128]]
theorem fields_fit (hl : ms.length = z.steps.length + 1) (short : (copath c).length ≤ 106) (n) (hn : n < 9) :
    (fieldsOf F σ fix garbled o hid α ms a c ctr)[n]!.length ≤ F.layout[n]!.2 ∧
      ∀ y ∈ (fieldsOf F σ fix garbled o hid α ms a c ctr)[n]!, y < 2 ^ F.layout[n]!.1 := by
  have hc := fills_spot.numb_lt c
  have hr : ctr.val < 2 ^ 39 := ctr.2
  interval_cases n <;> simp only [fieldsOf, Form.layout, List.getElem!_cons_succ, List.getElem!_cons_zero]
  · exact ⟨by simp, List.forall_mem_ofFn_iff.2 fun _ => (fills_at F).numb_lt _⟩
  · exact ⟨by rw [byProduct, List.length_ofFn, products_eq], List.forall_mem_ofFn_iff.2 fun _ => fills_mask.numb_lt _⟩
  · exact ⟨List.length_ofFn.le, List.forall_mem_ofFn_iff.2 fun _ => Gf.word_lt _⟩
  · refine ⟨(sent_total hl).le, fun y m => ?_⟩
    obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    exact Gf.word_lt _
  · exact ⟨List.length_ofFn.le, List.forall_mem_ofFn_iff.2 fun _ => Gf.word_lt _⟩
  · exact ⟨by rwa [List.length_map], List.forall_mem_map.2 fun _ _ => Fin.is_lt _⟩
  · exact ⟨List.length_ofFn.le, List.forall_mem_ofFn_iff.2 fun _ => Fin.is_lt _⟩
  · exact ⟨le_rfl, List.forall_mem_cons.2 ⟨by omega, List.forall_mem_singleton.2 σ.2⟩⟩
  · exact ⟨le_rfl, List.forall_mem_singleton.2 (by omega)⟩
end
theorem encode_eq {co} (π : Proof (F.ops co)) : F.encode π = le F.length ((F.layout.zip (fieldsOf F π.sent π.fix π.garbled π.opening
    π.hidden π.later.α (π.later.m1 :: List.ofFn π.later.msgs) π.later.a π.later.c π.later.ctr)).foldr
      (fun y rest => Nat.ofDigits (2 ^ y.1.1) y.2 + 2 ^ (y.1.1 * y.1.2) * rest) 0) := by
  unfold Form.encode fieldsOf; rfl
theorem decode_le (hF : F.ℓ % 8 = 0) (σ fix garbled o hid α) (m1 : Fin 2 → K) (msgs : Fin z.steps.length → Fin 2 → K) (a c ctr)
    (ho : o.length = (copath c).length) (short : (copath c).length ≤ 106)
    (shaped : ∀ t (i : Fin 2), sizeAt z t ≤ i → (m1 :: List.ofFn msgs).getD t 0 i = 0) (x : ℕ)
    (item : ∀ n i, n < 9 → i < F.layout[n]!.2 → F.item x n i = (fieldsOf F σ fix garbled o hid α (m1 :: List.ofFn msgs) a c ctr)[n]!.getD i 0)
    (lt : x < 2 ^ (F.layout.map fun x => x.1 * x.2).sum) :
    F.decode (le F.length x) = some ⟨σ, fix, garbled, o, hid, (), α, m1, msgs, a, c, ctr⟩ := by
  have hl : (m1 :: List.ofFn msgs).length = z.steps.length + 1 := by rw [List.length_cons, List.length_ofFn]
  have hc := fills_spot.numb_lt c
  have hr : ctr.val < 2 ^ 39 := ctr.2
  have len : 8 * F.length = (F.layout.map fun x => x.1 * x.2).sum := by
    simp only [Form.length, Form.layout, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  simp only [Form.decode, number_le, len, Nat.mod_eq_of_lt lt]
  have i7 : F.item x 7 0 = numb spotNo c + 2 ^ 121 * (ctr.val % 128) := item 7 0 (by omega) two_pos
  have ec : (bits spotNo (F.item x 7 0) : G.Chal) = c := by
    rw [← bits_numb spotNo_injective c]
    funext p; simp only [bits]; rw [i7, bit_add hc, if_pos (spotNo_lt p)]
  have i0 (i : Fin 11) : F.item x 0 i = numb F.at' (fix.1 ⟨i, trivial⟩) :=
    (item 0 i (by omega) i.2).trans (getD_ofFn (f := fun i => numb F.at' (fix.1 ⟨i, trivial⟩)) (by rfl) i)
  have i2 (i : Fin 4) : F.item x 2 i = (α i).word := (item 2 i (by omega) i.2).trans (getD_ofFn (f := fun i => (α i).word) (by rfl) i)
  have i4 (i : Fin 8) : F.item x 4 i = (a i).word := (item 4 i (by omega) i.2).trans (getD_ofFn (f := fun i => (a i).word) (by rfl) i)
  have i6 (i : Fin 11) : F.item x 6 i = (hid i).val := (item 6 i (by omega) i.2).trans (getD_ofFn (f := fun i => (hid i).val) (by rfl) i)
  have i1 : ∀ i < 312, F.item x 1 i = (byProduct fun e => numb maskNo (garbled e)).getD i 0 := fun i h => by
    simpa only [fieldsOf, List.getElem!_cons_succ, List.getElem!_cons_zero] using item 1 i (by omega) h
  have i5 : ∀ i < 106, F.item x 5 i = ((copath c).map fun p => (o.getD ((tops c 1).idxOf p) 0).val).getD i 0 :=
    fun i h => item 5 i (by omega) h
  have msg : ∀ t, F.message x t = (m1 :: List.ofFn msgs).getD t 0 := fun t => funext fun i => by
    have := shaped t i
    unfold Form.message sizeAt at *
    cases e : z.steps[t]? with
    | none => exact (this (by simp [e])).symm
    | some s =>
      rw [Option.elim_some]; split
      · next h => rw [(item 3 _ (by omega) ((fills_pad z).lt _)).trans (sent_getD hl e i h), Gf.ofWord_word]
      · next h => exact (this (by simpa [e] using h)).symm
  rw [ec, if_pos ⟨le_length .., short, fun i h h' => (i5 i h).trans (List.getD_eq_default _ _ (by rwa [List.length_map]))⟩]
  congr 2
  · exact (congrArg (word 128) (item 7 1 (by omega) one_lt_two)).trans (word_self σ)
  · refine Prod.ext (funext fun i => ?_) (funext fun m => funext fun p => (p.2 trivial).elim)
    exact (congrArg (bits F.at') (i0 i.1)).trans (bits_numb (fills_at F).inj _)
  · funext e
    refine (congrArg (bits maskNo) (i1 _ (prodNo_lt e) |>.trans ?_)).trans
      (bits_numb fills_mask.inj _)
    rw [byProduct, prodNo, getD_ofFn rfl, Equiv.symm_apply_apply]
  · have p := tops_perm c
    have nd : (tops c 1).Nodup := p.nodup_iff.2 ((List.nodup_range' ..).filter _)
    refine List.ext_getElem (by rw [List.length_map, p.length_eq, ho]) fun i h1 h2 => ?_
    rw [List.length_map] at h1
    have m := List.idxOf_lt_length_of_mem (p.mem_iff.1 (List.getElem_mem h1))
    rw [List.getElem_map, i5 _ (by omega), List.getD_eq_getElem _ _ (by simpa using m), List.getElem_map,
      List.getElem_idxOf, nd.idxOf_getElem, List.getD_eq_getElem _ _ h2, word_self]
  · funext i
    exact (congrArg (word 256) (i6 i)).trans (word_self _)
  · congr 1
    · funext r; exact (congrArg Gf.ofWord (i2 r)).trans (Gf.ofWord_word _)
    · exact msg 0
    · funext r; rw [msg, List.getD_cons_succ, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact r.2), List.getElem_ofFn]; rfl
    · funext r; exact (congrArg Gf.ofWord (i4 r)).trans (Gf.ofWord_word _)
    · rw [i7, show F.item x 8 0 = ctr.val / 128 from item 8 0 (by omega) one_pos]
      exact (congrArg (word 39) (by omega)).trans (word_self ctr)
theorem decode_encode (hF : F.ℓ % 8 = 0) {co} (π : Proof (F.ops co)) (ho : π.opening.length = (copath π.later.c).length)
    (short : (copath π.later.c).length ≤ 106)
    (shaped : ∀ t (i : Fin 2), sizeAt z t ≤ i → List.getD (α := Fin 2 → K) (π.later.m1 :: List.ofFn π.later.msgs) t 0 i = 0) :
    F.decode (F.encode π) = some (recast F π) :=
  have fit := fields_fit F π.sent π.fix π.garbled π.opening π.hidden π.later.α (π.later.m1 :: List.ofFn π.later.msgs) π.later.a _
    π.later.ctr (congrArg (· + 1) List.length_ofFn) short
  (congrArg F.decode (encode_eq F π)).trans
    (decode_le F hF _ _ _ _ _ _ _ _ _ _ _ ho short shaped _ (item_join F _ rfl fit) (join_lt F.layout _ rfl fit))
end VrfRefine.Rotatable
