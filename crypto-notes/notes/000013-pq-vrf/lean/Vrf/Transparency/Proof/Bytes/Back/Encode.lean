import Vrf.Transparency.Proof.Bytes.Back.Tree
import Vrf.Transparency.Proof.Bytes.Hide.Tools
/-! # A proof is read back from its bytes -/
noncomputable section
namespace Vrf.Transparency.Bytes.Back
open Classical Common Vrf.Vole Vrf.Math Finset

theorem bit_mod (x n i : ℕ) : bit (x % 2 ^ n) i = if i < n then bit x i else 0 := by
  by_cases h : i < n <;> simp [bit, Nat.testBit_mod_two_pow, h]
theorem bit_field (x a n i : ℕ) : bit (field x a n) i = if i < n then bit x (a + i) else 0 := by
  rw [field, bit_mod, bit, Nat.testBit_div_two_pow, Nat.add_comm]; rfl
theorem bit_of_lt {x k i : ℕ} (h : x < 2 ^ k) (l : k ≤ i) : bit x i = 0 := by
  rw [bit, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos l))]; rfl
theorem number_le (n k : ℕ) : number (le n k) = k % 2 ^ (8 * n) := by
  have : le n k = le n (k % 256 ^ n) := List.ext_getElem (by simp) fun i h _ => by
    simp only [length_le] at h
    refine (List.getElem_map ..).trans (.trans (Fin.ext ?_) (List.getElem_map ..).symm)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp only [Fin.val_ofNat, List.getElem_range]
    rw [add_assoc, pow_add, Nat.mod_mul_right_div_self, pow_succ', Nat.mod_mul_right_mod]
  rw [this, Bytes.number_le (Nat.mod_lt _ (by positivity)), pow_mul]; rfl
theorem bit_add {a k : ℕ} (h : a < 2 ^ k) (b i : ℕ) : bit (a + 2 ^ k * b) i = if i < k then bit a i else bit b (i - k) := by
  rw [Nat.add_comm, bit, Nat.testBit_two_pow_mul_add _ h]; split_ifs <;> simp_all [bit]
theorem bit_ofDigits {w : ℕ} (hw : 0 < w) (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ w) (i : ℕ) :
    bit (Nat.ofDigits (2 ^ w) l) i = bit (l.getD (i / w) 0) (i % w) := by
  induction l generalizing i with
  | nil => simp [bit]
  | cons a l ih =>
    rw [Nat.ofDigits_cons, bit_add (h a (by simp)), ih fun x m => h x (by simp [m])]
    split
    · rw [Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›]; rfl
    · rw [Nat.div_eq_sub_div (a := i) hw (by omega), Nat.mod_eq_sub_mod (a := i) (by omega)]; rfl
theorem ofDigits_lt {w : ℕ} (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ w) : Nat.ofDigits (2 ^ w) l < 2 ^ (w * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x m => h x (by simp [m])
    have := h a (by simp)
    rw [Nat.ofDigits_cons, List.length_cons, Nat.mul_succ, pow_add]; nlinarith
theorem field_join (lay : List (ℕ × ℕ)) (fields : List (List ℕ)) (h : fields.length = lay.length)
    (fit : ∀ n < lay.length, fields[n]!.length ≤ lay[n]!.2 ∧ ∀ y ∈ fields[n]!, y < 2 ^ lay[n]!.1) (n i : ℕ) (hn : n < lay.length)
    (hi : i < lay[n]!.2) : field ((lay.zip fields).foldr (fun y rest => Nat.ofDigits (2 ^ y.1.1) y.2 + 2 ^ (y.1.1 * y.1.2) * rest) 0)
      (((lay.take n).map fun y => y.1 * y.2).sum + i * (lay.getD n 0).1) (lay.getD n 0).1 = fields[n]!.getD i 0 := by
  induction lay generalizing fields n with
  | nil => simp at hn
  | cons y lay ih =>
    obtain _ | ⟨l, fields⟩ := fields
    · simp at h
    obtain ⟨w, c⟩ := y
    obtain ⟨f1, f2⟩ : l.length ≤ c ∧ ∀ y ∈ l, y < 2 ^ w := fit 0 (by simp)
    have lt : Nat.ofDigits (2 ^ w) l < 2 ^ (w * c) :=
      (ofDigits_lt l f2).trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ f1))
    rw [List.zip_cons_cons, List.foldr_cons]
    refine eq_of_bit fun j => ?_
    rw [bit_field, bit_add lt]
    cases n with
    | zero =>
      change (if j < w then if 0 + i * w + j < w * c then bit _ (0 + i * w + j) else _ else _) = bit (l.getD i 0) j
      have hi : (i + 1) * w ≤ c * w := Nat.mul_le_mul_right w hi
      split
      · next b =>
        rw [if_pos (by linarith), bit_ofDigits (by omega) _ f2, Nat.zero_add, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.add_mul_mod_self_right, Nat.div_eq_of_lt b, Nat.mod_eq_of_lt b, Nat.zero_add]
      · refine (bit_of_lt (k := w) ?_ (by omega)).symm
        rw [List.getD_eq_getElem?_getD]
        cases e : l[i]?
        exacts [Nat.two_pow_pos w, f2 _ (List.mem_of_getElem? e)]
    | succ n =>
      have := congrArg (bit · j) (ih fields (by simpa using h) (fun k hk => by simpa using fit (k + 1) (by simpa using hk)) n
        (by simpa using hn) (by simpa using hi))
      simp only [bit_field] at this
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ, List.getElem!_cons_succ, Nat.add_assoc,
        Nat.add_sub_cancel_left, Nat.not_lt.2 (Nat.le_add_right ..), if_false] at this ⊢
      exact this
structure Fills {ι : Type} (pos : ι → ℕ) (n : ℕ) : Prop where
  (inj : pos.Injective) (lt : ∀ k, pos k < n)
theorem Fills.numb_lt {ι : Type} [Fintype ι] {pos : ι → ℕ} {n} (h : Fills pos n) (b : Bits ι) : numb pos b < 2 ^ n := Bytes.numb_lt h.inj b h.lt
theorem products_eq : ∑ k, (Crt.places k).forms.length = 312 := by decide +kernel
theorem prodNo_lt (e) : prodNo e < 312 := (finSigmaFinEquiv e).2.trans_eq products_eq
variable (z : Size)
theorem nodup_steps : z.steps.Nodup := by
  have inj : ∀ {n} (f : Fin n → z.Step), f.Injective → ((List.finRange n).map f).Nodup := fun f h => (List.nodup_finRange _).map h
  simp only [Size.steps, List.nodup_append, List.nodup_flatMap]
  refine ⟨⟨inj _ fun _ _ h => by simpa using h, inj _ fun _ _ h => by simpa using h, by simp⟩, ⟨fun d _ => ?_, ?_⟩, ?_⟩
  · simp only [Size.layer, List.nodup_append, List.nodup_cons, List.cons_append]
    refine ⟨⟨inj _ fun _ _ h => by simpa using h, ⟨by simp, inj _ fun _ _ h => by simpa using h⟩, by simp⟩, by simp, ?_⟩
    intro a h; cases a <;> simp at h ⊢
  · refine (List.nodup_reverse.2 (List.nodup_finRange _)).imp fun {d d'} n s h h' => n ?_
    cases s <;> simp [Size.layer] at h h' <;> simp_all
  · intro a h b h'
    simp only [List.mem_flatMap] at h'
    obtain ⟨d, -, h'⟩ := h'
    rintro rfl
    cases a <;> simp [Size.layer] at h h'
theorem fills_pad : Fills (padNo (z := z)) (pads z) := ⟨padNo_inj, padNo_lt'⟩
variable {z}
theorem length_flat (f : ℕ → List ℕ) (n : ℕ) : ((List.range n).flatMap f).length = ∑ u ∈ range n, (f u).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, sum_range_succ]; simp
theorem getD_flat (f : ℕ → List ℕ) {n t i : ℕ} (ht : t < n) (hi : i < (f t).length) :
    ((List.range n).flatMap f).getD (∑ u ∈ range t, (f u).length + i) 0 = (f t).getD i 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt ht
  rw [add_assoc, List.range_add, List.flatMap_append, List.getD_append_right _ _ _ _ (by rw [length_flat]; omega), length_flat,
    Nat.add_sub_cancel_left, List.range_succ_eq_map, List.map_cons, List.flatMap_cons, Nat.add_zero, List.getD_append _ _ _ _ hi]
theorem sum_take {α : Type} (f : α → ℕ) (l : List α) (t : ℕ) : ∑ u ∈ range t, (l[u]?).elim 0 f = ((l.take t).map f).sum := by
  induction t with
  | zero => rfl
  | succ t ih => rw [sum_range_succ, ih, List.take_add_one]; cases l[t]? <;> simp
variable {cap : ℕ} {T R J W : Type} [Fintype T] [Fintype W] {L : Lists K (Empty ⊕ T) R J W z} (F : Form cap L)
theorem fills_at : Fills F.at' F.ℓ := ⟨fun _ _ e => F.wit.injective (Fin.ext e), fun k => (F.wit k).2⟩
theorem fills_mask : Fills (maskNo (T := T) (z := z)) (masks z) := ⟨maskNo_inj, maskNo_lt⟩
theorem fills_spot : Fills spotNo 121 := ⟨spotNo_inj, spotNo_lt⟩
omit [Fintype W] in
/-- The number that lists of items give, as in Form.encode. A short list is filled with zeros. -/
theorem item_join (F : Form cap L) (fields : List (List ℕ)) (h : fields.length = 9)
    (fit : ∀ n < 9, fields[n]!.length ≤ F.layout[n]!.2 ∧ ∀ y ∈ fields[n]!, y < 2 ^ F.layout[n]!.1) (n i : ℕ) (hn : n < 9)
    (hi : i < F.layout[n]!.2) : F.item ((F.layout.zip fields).foldr
      (fun y rest => Nat.ofDigits (2 ^ y.1.1) y.2 + 2 ^ (y.1.1 * y.1.2) * rest) 0) n i = fields[n]!.getD i 0 :=
  field_join F.layout fields h fit n i hn hi
theorem size_le (s : z.Step) : s.size ≤ 2 := by cases s <;> simp [Size.Step.size]
theorem length_sent (t m) : (sent z t m).length = (z.steps[t]?).elim 0 (·.size) := by
  rw [sent, List.length_map, List.length_take, List.length_ofFn]
  cases z.steps[t]?; exacts [rfl, min_eq_left (size_le _)]
/-- The elements sent, for the messages m 0, m 1, …. -/
def flat (z : Size) (m : ℕ → Fin 2 → K) : List ℕ := (List.range (z.steps.length + 1)).flatMap fun t => sent z t (m t)
theorem length_flat' (m) : (flat z m).length = pads z := by
  simp only [flat, length_flat, length_sent, sum_take, pads, List.take_of_length_le (Nat.le_succ _)]
theorem getD_flat' (m) {t s} (h : z.steps[t]? = some s) (i : Fin 2) (hi : i.val < s.size) :
    (flat z m).getD (padNo ⟨s, i, hi⟩) 0 = (m t i).word := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have := getD_flat (fun t => sent z t (m t)) (Nat.lt_succ_of_lt lt) (i := i) (by rw [length_sent, h]; exact hi)
  simp only [length_sent, sum_take] at this
  rw [padNo, (nodup_steps z).idxOf_getElem, flat, this, sent, h]
  simp [List.getD_eq_getElem?_getD, hi]
  fin_cases i <;> rfl
theorem getD_ofFn {n} (f : Fin n → ℕ) (i : Fin n) : (List.ofFn f).getD i 0 = f i := by simp [List.getD_eq_getElem?_getD]
theorem word_self {n} (a : Word n) : word n a.val = a := Fin.ext (Nat.mod_eq_of_lt a.2)
omit [Fintype W] in
theorem item_mod (hl : F.ℓ % 8 = 0) (x : ℕ) {n i : ℕ} (hn : n < 9) (hi : i < F.layout[n]!.2) :
    F.item (x % 2 ^ (8 * F.length)) n i = F.item x n i := by
  refine eq_of_bit fun j => ?_
  simp only [Form.item, bit_field, bit_mod]
  split
  · next b =>
    rw [if_pos]
    have : ∀ a w c : ℕ, i < c → j < w → a + i * w + j < a + w * c := fun a w c h h' => by nlinarith
    interval_cases n <;> refine (this _ _ _ hi b).trans_le ?_ <;> simp [Form.length, Form.layout] <;> omega
  · rfl

theorem fit_byProduct {f : G.E → ℕ} {n} (h : ∀ e, f e < n) : (byProduct f).length ≤ 312 ∧ ∀ y ∈ byProduct f, y < n := by
  rw [byProduct, List.length_ofFn, List.forall_mem_ofFn_iff]; exact ⟨products_eq.le, fun _ => h _⟩
theorem getD_byProduct (f : G.E → ℕ) (e) : (byProduct f).getD (prodNo e) 0 = f e := by
  rw [byProduct, prodNo, getD_ofFn, Equiv.symm_apply_apply]
theorem bits_low {ι : Type} [Fintype ι] {pos : ι → ℕ} {n} (h : Fills pos n) (b : Bits ι) (y : ℕ) : bits pos (numb pos b + 2 ^ n * y) = b :=
  funext fun k => by rw [bits, bit_add (h.numb_lt b), if_pos (h.lt k), bit_numb h.inj]
theorem decode_encode (hl : F.ℓ % 8 = 0) {co} (σ : Word 128) (fix : {i // G.lead i} → Bits T) (garbled : G.E → Bits (shape T z).Mask)
    (o : List (Word 128)) (hidden : Fin 11 → Word 256) (α : Fin 4 → K) (a : Fin 8 → K) (c : G.Chal) (ctr : Word 39)
    (ho : o.length = (tops c 1).length) (hc : (copath c).length ≤ 106) (m : ℕ → Fin 2 → K)
    (hm : ∀ t (i : Fin 2), (z.steps[t]?).elim 0 (·.size) ≤ i.val → m t i = 0) :
    F.decode (F.encode (coins := co) ⟨σ, (fix, 0), garbled, o, hidden, (), α, m 0, fun r => m (r.val + 1), a, c, ctr⟩) =
      some ⟨σ, (fix, 0), garbled, o, hidden, (), α, m 0, fun r => m (r.val + 1), a, c, ctr⟩ := by
  have em : ((m 0 :: List.ofFn fun r : Fin z.steps.length => m (r.val + 1)).zipIdx.flatMap fun m => sent z m.2 m.1) = flat z m := by
    have : (m 0 :: List.ofFn fun r : Fin z.steps.length => m (r.val + 1)).zipIdx = (List.range (z.steps.length + 1)).map fun t => (m t, t) :=
      List.ext_getElem (by simp) fun i _ _ => by cases i <;> simp [add_comm]
    rw [this, List.flatMap_map, flat]
  have c121 := fills_spot.numb_lt c
  have ct : ctr.val < 2 ^ 39 := ctr.2
  generalize hb : F.encode (coins := co) ⟨σ, (fix, 0), garbled, o, hidden, (), α, m 0, fun r => m (r.val + 1), a, c, ctr⟩ = b
  have it : ∀ n < 9, ∀ i < F.layout[n]!.2, F.item (number b) n i = ([List.ofFn fun i : Fin 11 => numb F.at' (fix ⟨i, trivial⟩),
      byProduct fun e => numb maskNo (garbled e), words α, flat z m, words a,
      (copath c).map fun p => (o.getD ((tops c 1).idxOf p) 0).val, List.ofFn fun i : Fin 11 => (hidden i).val,
      [numb spotNo c + 2 ^ 121 * (ctr % 128), σ.val], [ctr / 128]] : List (List ℕ))[n]!.getD i 0 := fun n hn i hi => by
    rw [← hb, ← em, Form.encode, number_le, item_mod F hl _ hn hi]
    refine item_join F _ rfl (fun n hn => ?_) n i hn hi
    interval_cases n <;> simp only [Form.layout, List.getElem!_cons_succ, List.getElem!_cons_zero]
    · exact ⟨(List.length_ofFn ..).le, List.forall_mem_ofFn_iff.2 fun _ => (fills_at F).numb_lt _⟩
    · exact fit_byProduct fun _ => fills_mask.numb_lt _
    · exact ⟨(List.length_ofFn ..).le, List.forall_mem_ofFn_iff.2 fun _ => Gf.word_lt _⟩
    · refine ⟨(congrArg List.length em).trans_le (length_flat' m).le, fun y hy => ?_⟩
      obtain ⟨_, -, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
      exact Gf.word_lt _
    · exact ⟨(List.length_ofFn ..).le, List.forall_mem_ofFn_iff.2 fun _ => Gf.word_lt _⟩
    · exact ⟨(List.length_map ..).trans_le hc, List.forall_mem_map.2 fun _ _ => Fin.isLt _⟩
    · exact ⟨(List.length_ofFn ..).le, List.forall_mem_ofFn_iff.2 fun _ => Fin.isLt _⟩
    · refine ⟨le_rfl, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 σ.2⟩⟩
      show numb spotNo c + 2 ^ 121 * (ctr.val % 128) < 2 ^ 128
      omega
    · refine ⟨le_rfl, List.forall_mem_singleton.2 ?_⟩
      show ctr.val / 128 < 2 ^ 32
      omega
  have i7 : F.item (number b) 7 0 = numb spotNo c + 2 ^ 121 * (ctr % 128) := it 7 (by omega) 0 two_pos
  have i0 (i : Fin 11) : F.item (number b) 0 i = numb F.at' (fix ⟨i, trivial⟩) :=
    (it 0 (by omega) _ i.2).trans (getD_ofFn (fun i : Fin 11 => numb F.at' (fix ⟨i, trivial⟩)) i)
  have i2 (i : Fin 4) : F.item (number b) 2 i = (α i).word := (it 2 (by omega) _ i.2).trans (getD_ofFn (fun i => (α i).word) i)
  have i4 (i : Fin 8) : F.item (number b) 4 i = (a i).word := (it 4 (by omega) _ i.2).trans (getD_ofFn (fun i => (a i).word) i)
  have i6 (i : Fin 11) : F.item (number b) 6 i = (hidden i).val := (it 6 (by omega) _ i.2).trans (getD_ofFn (fun i => (hidden i).val) i)
  have i1 (e) : F.item (number b) 1 (prodNo e) = numb maskNo (garbled e) := by
    have := it 1 (by omega) _ (prodNo_lt e)
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at this
    rw [this, getD_byProduct]
  have ec : bits spotNo (F.item (number b) 7 0) = c := by rw [i7, bits_low fills_spot]
  have i5 (i) (hi : i < 106) : F.item (number b) 5 i = ((copath c).map fun p => (o.getD ((tops c 1).idxOf p) 0).val).getD i 0 :=
    it 5 (by omega) i hi
  have msg (t) : F.message (number b) t = m t := funext fun i => by
    rw [Form.message]
    cases e : z.steps[t]? with
    | none => exact (hm t i (by rw [e]; exact Nat.zero_le _)).symm
    | some s =>
      dsimp only [Option.elim]; split
      · next h => rw [it 3 (by omega) _ ((fills_pad z).lt _)]; exact (congrArg _ (getD_flat' m e i h)).trans (Gf.ofWord_word _)
      · next h => exact (hm t i (by rw [e]; exact not_lt.1 h)).symm
  simp only [Form.decode, ec, msg]
  rw [if_pos ⟨by rw [← hb]; simp [Form.encode, le], hc, fun i hi h => by
    rw [i5 i hi, List.getD_eq_default _ _ (by rwa [List.length_map])]⟩]
  congr 2
  · rw [it 7 (by omega) 1 one_lt_two]; exact word_self σ
  · refine Prod.ext (funext fun i => ?_) rfl
    exact (congrArg _ (i0 i.1)).trans (bits_numb (fills_at F).inj _)
  · funext e
    exact (congrArg _ (i1 e)).trans (bits_numb fills_mask.inj _)
  · refine List.ext_getElem (by rw [List.length_map, ho]) fun i h₁ h₂ => ?_
    have h₃ : i < (tops c 1).length := ho ▸ h₂
    have mem := (tops_perm c).subset (List.getElem_mem h₃)
    have lt := List.idxOf_lt_length_of_mem mem
    rw [List.getElem_map, i5 _ (lt.trans_le hc), List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, List.getElem_idxOf,
      ((tops_perm c).nodup_iff.2 ((List.nodup_range' ..).filter _)).idxOf_getElem, List.getD_eq_getElem _ _ h₂, word_self]
  · funext i
    exact (congrArg _ (i6 i)).trans (word_self _)
  · congr 1
    · funext r; exact (congrArg _ (i2 r)).trans (Gf.ofWord_word _)
    · funext r; exact (congrArg _ (i4 r)).trans (Gf.ofWord_word _)
    · rw [i7, show F.item (number b) 8 0 = ctr / 128 from it 8 (by omega) 0 one_pos]
      refine Fin.ext ?_
      show _ % 2 ^ 39 = ctr.val
      omega
theorem decode_encode' (hl : F.ℓ % 8 = 0) {co} (π : Proof (F.ops co)) (ho : π.opening.length = (tops π.later.c 1).length)
    (hc : (copath π.later.c).length ≤ 106) (m : ℕ → Fin 2 → K) (h0 : π.later.m1 = m 0) (h1 : ∀ r, π.later.msgs r = m (r.val + 1))
    (hm : ∀ t (i : Fin 2), (z.steps[t]?).elim 0 (·.size) ≤ i.val → m t i = 0) : F.decode (F.encode π) = some { π with } := by
  obtain ⟨σ, ⟨fix, side⟩, garbled, o, hidden, ⟨_, α, m1, msgs, a, c, ctr⟩⟩ := π
  obtain rfl : side = 0 := funext fun _ => funext fun p => (p.2 trivial).elim
  obtain rfl : m1 = m 0 := h0
  obtain rfl : msgs = fun r => m (r.val + 1) := funext h1
  exact decode_encode F hl σ fix garbled o hidden α a c ctr ho hc m hm
end Vrf.Transparency.Bytes.Back
