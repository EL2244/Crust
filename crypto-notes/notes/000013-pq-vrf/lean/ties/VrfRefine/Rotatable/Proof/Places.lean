import VrfRefine.Rotatable.Proof.Tags
/-! # Places of bits, pads and masks -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Finset Classical

/-- pos numbers ι by the numbers under n. -/
structure Fills {ι : Type} (pos : ι → ℕ) (n : ℕ) : Prop where
  (inj : pos.Injective) (onto : ∀ i < n, ∃ k, pos k = i) (lt : ∀ k, pos k < n)
theorem Fills.sum {ι M : Type} [Fintype ι] [AddCommMonoid M] {pos : ι → ℕ} {n} (h : Fills pos n) (f : ℕ → M) :
    ∑ k, f (pos k) = ∑ i ∈ range n, f i :=
  sum_bij (fun k _ => pos k) (fun k _ => mem_range.2 (h.lt k)) (fun _ _ _ _ e => h.inj e)
    (fun i m => (h.onto i (mem_range.1 m)).imp fun _ e => ⟨mem_univ _, e⟩) fun _ _ => rfl
theorem Fills.of_sum {ι : Type} [Fintype ι] {pos : ι → ℕ} {n} (h : ∀ f : ℕ → ℕ, ∑ k, f (pos k) = ∑ i ∈ range n, f i) : Fills pos n := by
  have c : ∀ i, #{k | pos k = i} = if i < n then 1 else 0 := fun i => by
    rw [card_filter, h fun j => if j = i then 1 else 0, sum_ite_eq']; simp only [mem_range]
  refine ⟨fun a b e => card_le_one.1 (show #{k | pos k = pos b} ≤ 1 by rw [c]; split <;> omega) a (by simpa) b (by simp),
    fun i hi => ?_, fun k => ?_⟩
  · obtain ⟨k, m⟩ := card_pos.1 (show 0 < #{k | pos k = i} by rw [c, if_pos hi]; omega)
    exact ⟨k, by simpa using m⟩
  · by_contra n'
    have := c (pos k)
    rw [if_neg n', card_eq_zero, filter_eq_empty_iff] at this
    exact this (mem_univ k) rfl
/-- The number whose bits under n are f. -/
theorem Fills.numb {ι : Type} [Fintype ι] {pos : ι → ℕ} {n} (h : Fills pos n) {x : ℕ} {f : ℕ → F2} (e : bit x = lowBits n f) :
    numb pos (fun k => f (pos k)) = x := by
  have : (fun k => f (pos k)) = bits pos x := funext fun k => by simp [bits, e, lowBits, h.lt k]
  rw [this, numb_bits h.inj h.onto h.lt]
  exact eq_of_bit fun i => by rw [bit_mod, e]; simp only [lowBits]; split_ifs <;> rfl
theorem Fills.bit_numb {ι : Type} [Fintype ι] {pos : ι → ℕ} {n} (h : Fills pos n) (b : Bits ι) :
    bit (Bytes.numb pos b) = lowBits n (bit (Bytes.numb pos b)) := funext fun i => by
  simp only [lowBits]
  split_ifs with l
  exacts [rfl, bit_numb_of_not h.inj b fun k e => l (e ▸ h.lt k)]
theorem Fills.numb_lt {ι : Type} [Fintype ι] {pos : ι → ℕ} {n} (h : Fills pos n) (b : Bits ι) : Bytes.numb pos b < 2 ^ n := by
  have : Bytes.numb pos b = Bytes.numb pos b % 2 ^ n := eq_of_bit fun i => by rw [bit_mod]; exact congrFun (h.bit_numb b) i
  rw [this]; exact Nat.mod_lt _ (by positivity)

theorem sum_offsets {α : Type} (size : α → ℕ) (l : List α) (nd : l.Nodup) (f : ℕ → ℕ) :
    (l.map fun a => ∑ i ∈ range (size a), f (((l.take (l.idxOf a)).map size).sum + i)).sum = ∑ i ∈ range (l.map size).sum, f i := by
  induction l generalizing f with
  | nil => simp
  | cons b t ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, sum_range_add, ← ih nd.of_cons fun i => f (size b + i)]
    congr 1
    · simp
    · refine congrArg _ (List.map_congr_left fun a m => ?_)
      rw [List.idxOf_cons_ne _ fun e => (List.nodup_cons.1 nd).1 (by rw [e]; exact m)]
      simp [add_assoc]
variable (z : Size)
theorem mem_steps (s : z.Step) : s ∈ z.steps := by cases s <;> simp [Size.steps, Size.layer]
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
theorem fills_pad : Fills (padNo (z := z)) (pads z) := .of_sum fun f => by
  rw [pads, ← sum_offsets _ _ (nodup_steps z), Fintype.sum_sigma, ← List.sum_toFinset _ (nodup_steps z)]
  refine sum_congr (by ext s; simp [mem_steps]) fun s _ => ?_
  rw [← Fin.sum_univ_eq_sum_range fun i => f (_ + i)]; rfl
variable {z} {cap : ℕ} {T R' J W : Type} [Fintype T] [Fintype W] {L : Lists K (Empty ⊕ T) R' J W z} (F : Form cap L)
theorem fills_at : Fills F.at' F.ℓ :=
  ⟨fun _ _ e => F.wit.injective (Fin.ext e), fun i h => ⟨F.wit.symm ⟨i, h⟩, by simp [Form.at']⟩, fun k => (F.wit k).2⟩
theorem fills_mask : Fills (maskNo (T := T) (z := z)) (masks z) := .of_sum fun f => by
  simp only [Fintype.sum_sum_type, maskNo, masks, sum_range_add]
  rw [(fills_pad z).sum fun i => f (8 + i), Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range fun i => f (8 + pads z + i)]
  ring
theorem fills_spot : Fills spotNo 121 := ⟨spotNo_injective, spotNo_onto, spotNo_lt⟩
theorem fills_index (i : Fin 11) : Fills (index (n := G.n i)) 2048 :=
  ⟨fun _ _ => index_inj, fun j h => ⟨bits Fin.val j, by rw [index_bits]; omega⟩, index_lt i⟩
theorem sum_xor {M : Type} [AddCommMonoid M] {o : ℕ} (ho : o < 2048) (f : ℕ → ℕ → M) :
    ∑ j ∈ range 2048, f j (j ^^^ o) = ∑ j ∈ range 2048, f (j ^^^ o) j :=
  sum_nbij' (· ^^^ o) (· ^^^ o) (fun j m => mem_range.2 (Nat.xor_lt_two_pow (n := 11) (mem_range.1 m) ho))
    (fun j m => mem_range.2 (Nat.xor_lt_two_pow (n := 11) (mem_range.1 m) ho)) (by simp) (by simp) (by simp)
end VrfRefine.Rotatable
