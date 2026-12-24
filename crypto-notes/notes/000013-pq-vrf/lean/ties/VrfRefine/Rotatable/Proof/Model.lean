import VrfRefine.Rotatable.Proof.Calls
/-! # The model's rows, tags and challenges, by numbers -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Finset Vrf.Vole.Gadget Vrf.Vole.Shape Classical
variable {cap : ℕ} {g : Table cap} {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z}
variable (F : Form cap L)

theorem sum_univ_congr {α M : Type} [AddCommMonoid M] {i j : Fintype α} {f f' : α → M} (h : ∀ x, f x = f' x) :
    (@univ α i).sum f = (@univ α j).sum f' := by rw [Subsingleton.elim i j]; exact sum_congr rfl fun x _ => h x
theorem label_whole (G : Gadget) {T P A B : Type} [Fintype T] [Fintype P] [Fintype A] [Fintype B] [Inhabited A] [Inhabited B] {a b}
    (r : (G.whole T P A B a b).Rows) (e k) : Shape.label r e k = ∑ p, G.g e p * (r p.1).1 (.inr k) := by
  simp [Shape.label, LinearMap.funLeft_apply, Finset.sum_apply]
theorem spot_part {G : Gadget} (c : G.Chal) (i b) : spot c ⟨i, b⟩ = bit (index (part c i)) b := (bit_numb Fin.val_injective (part c i) b).symm
def cutOf (f : ℕ → F2) {n : ℕ} : Bits (Empty ⊕ T) × ((shape T z).Mask → Idx n) :=
  (Sum.elim nofun fun k => f (F.at' k), fun m t => f (F.ℓ + 11 * maskNo m + t))
def rowsOf (row : ℕ → ℕ → F2) : (shape T z).Rows := fun p => cutOf F (row (11 * p.1.val + p.2.val))
def tagsOf (c : ℕ → K) : (shape T z).Tags := (point F c fun i => c (F.ℓ + 8 + i), fun m => c (F.ℓ + maskNo (T := T) (z := z) (.inl m)))
theorem sum_pos {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ p : G.Pos, f (11 * p.1.val + p.2.val) = ∑ i ∈ range 121, f i := by
  rw [← sum_spot]; exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ => trivial) _ _ fun _ => rfl).symm
theorem label_rowsOf (row) (e : G.E) : label (rowsOf F row) e =
    fun k => (∑ p ∈ range 121, bit (deltaForm (prodNo e)) p • row p) (F.at' k) := by
  funext k
  rw [← sum_spot fun p => bit (deltaForm (prodNo e)) p • row p]
  rw [label_whole, Finset.sum_apply]
  exact sum_univ_congr fun p => by rw [g_eq]; rfl
theorem pos_lt (p : G.Pos) : p.2.val < 11 := p.2.2.trans_eq (by rw [gn])
theorem tags_rowsOf (row zz) : tags (rowsOf F row) (fun e m => zz (prodNo e) (maskNo m)) =
    tagsOf F (stack F.ℓ (witnessTag row) (maskTag row zz F.ℓ)) := by
  have y : ∀ m : (shape T z).Mask, ∑ p : G.Pos, G.treeWeight p ((rowsOf F row p).2 m) + ∑ e, zz (prodNo e) (maskNo m) • G.weight e =
      maskTag row zz F.ℓ (maskNo m) := fun m => by
    rw [maskTag, ← sum_pos, ← sum_prod]
    congr 1
    · refine sum_congr rfl fun p _ => ?_
      have := pos_lt p
      rw [treeWeight_eq, show (11 * p.1.val + p.2.val) / 11 = p.1.val by omega, show (11 * p.1.val + p.2.val) % 11 = p.2.val by omega,
        ← Fin.sum_univ_eq_sum_range]
      exact Fintype.sum_equiv (finCongr (by rw [gn])) _ _ fun _ => rfl
    · exact sum_congr rfl fun e _ => by rw [weight_eq]
  refine Prod.ext (funext ?_) (funext fun m => (y _).trans (by simp [tagsOf, stack]))
  rintro ((k | k) | a)
  · cases k
  · show G.lift _ = stack _ _ _ _
    rw [stack, if_pos ((fills_at F).lt k), lift_eq, witnessTag, ← sum_spot]; rfl
  · exact (y (.inr a)).trans (by simp [tagsOf, point, stack, maskNo, add_assoc])
theorem lines_tagsOf [IsEmpty L.NQ] (h : ℕ) (c y) (r : Fin 4) : Rel.lines (S := shape T z) L.rel
    (fun r k => Gf.ofWord (out g (.line h r (F.column k)) 0 128)) (tagsOf F c) y r = lineOf g h (F.ℓ + 8 + pads z) c r := by
  have : IsEmpty L.rel.NQ := ‹_›
  simp only [Rel.lines, lineOf, Fintype.sum_sum_type, sum_range_add, univ_eq_empty, sum_empty, tagsOf, point, Form.column,
    Sum.elim_inl, Sum.elim_inr, maskNo, zero_add, add_zero]
  rw [(fills_at F).sum fun i => Gf.ofWord (out g (.line h r i) 0 128) * c i,
    (fills_pad z).sum fun i => Gf.ofWord (out g (.line h r (F.ℓ + 8 + i)) 0 128) * c (F.ℓ + 8 + i),
    Fin.sum_univ_eq_sum_range (fun i => Gf.ofWord (out g (.line h r (F.ℓ + i)) 0 128) * c (F.ℓ + i)) 8,
    show F.ℓ + (8 + pads z + r) = F.ℓ + 8 + pads z + r by omega]
  ring
theorem form_eq (e : G.E) (x : ℕ) : form e (bits spotNo x : G.Chal) = ∑ i ∈ range 128, bit (deltaForm (prodNo e)) i * bit x i := by
  rw [show 128 = 121 + 7 from rfl, sum_range_add, ← sum_spot, sum_eq_zero (s := range 7) fun i _ => by
    rw [bit_of_lt (deltaForm_lt _) (by omega), zero_mul], add_zero]
  exact sum_univ_congr fun p => by rw [g_eq]; rfl
theorem chal_zero (x : ℕ) : (bits spotNo x : G.Chal) = 0 ↔ x % 2 ^ 121 = 0 := by
  rw [← numb_bits spotNo_injective spotNo_onto spotNo_lt]
  refine ⟨fun h => by simp [h, numb], fun h => funext fun p => ?_⟩
  rw [← bit_numb spotNo_injective (bits spotNo x) p, h, bit_zero']; rfl
theorem chal_eq (x y : ℕ) : (bits spotNo x : G.Chal) = bits spotNo y ↔ x % 2 ^ 121 = y % 2 ^ 121 := by
  refine ⟨fun h => by simp only [← numb_bits spotNo_injective spotNo_onto spotNo_lt, h], fun h => funext fun p => ?_⟩
  have := congrArg (bit · (spotNo p)) h
  rwa [bit_mod, bit_mod, if_pos (spotNo_lt p), if_pos (spotNo_lt p)] at this

variable {σ : Word 128} {S : ℕ → Option (Word 128)} {n : ℕ} (co : ℕ → Word 128)
theorem leaf_val (hn : F.tape ≤ 64 * n) (i : Fin 11) (j : Idx (G.n i)) {s} (h : S (nodeAt ⟨i, j⟩) = some s) :
    let t := val g ((F.ops co).leaf σ i j s)
    let a := leafAt g σ S n (22528 + 11 * index j + i)
    t.1.val = a.1 ∧ ((Sum.elim (0 : Bits Empty) t.2.1, t.2.2) : _ × _) = cutOf F (bit a.2) := by
  have h : S (22528 + 11 * index j + i) = some s := h
  simp only [val_map, val_H, leafAt, h, Option.elim, leafNode]
  refine ⟨?_, Prod.ext (funext ?_) (funext fun m => funext fun t => ?_)⟩
  · rw [← field_out g _ (256 + F.tape) 0 256 (by omega)]; simp [word, Bytes.field]
  · rintro (k | k)
    · cases k
    · have := (fills_at F).lt k
      simp only [cutOf, Sum.elim_inr, bits, out, bit_field, Form.tape] at hn ⊢
      rw [if_pos (by omega), if_pos (by omega), zero_add]
  · have := (fills_mask (T := T) (z := z)).lt m
    have : t.val < 11 := pos_lt ⟨i, t⟩
    simp only [cutOf, bits, out, bit_field, Form.tape] at hn ⊢
    rw [if_pos (by omega), if_pos (by omega)]; congr 1; omega
theorem cutOf_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → F2) {n} : (cutOf F (∑ i ∈ s, f i) : _ × (_ → Idx n)) = ∑ i ∈ s, cutOf F (f i) := by
  refine Prod.ext (funext ?_) (funext fun m => funext fun t => by simp [cutOf, Prod.snd_sum, Finset.sum_apply])
  rintro (k | k)
  · cases k
  · simp [cutOf, Prod.fst_sum, Finset.sum_apply]
theorem cutOf_zero {n} : (cutOf F 0 : _ × (_ → Idx n)) = 0 := by simpa using cutOf_sum F ∅ (fun _ : Unit => 0)
theorem bit_index {n : ℕ} (j : Idx n) (t : Fin (n + 1)) : bit (index j) t = j t := bit_numb Fin.val_injective j t
theorem rows_eq (hn : F.tape ≤ 64 * n) (x : ℕ) (s : (shape T z).Leaves (Word 128)) (t : (shape T z).Tapes)
    (h : ∀ i j, j ≠ part (bits spotNo x : G.Chal) i → S (nodeAt ⟨i, j⟩) = some (s i j) ∧ t i j = val g ((F.ops co).leaf σ i j (s i j))) :
    rows s t (bits spotNo x) = rowsOf F fun p => ∑ j ∈ range 2048, if j.testBit (p % 11) then
      bit (leafAt g σ S n (22528 + 11 * (j ^^^ hid x (p / 11)) + p / 11)).2 else 0 := by
  funext ⟨i, b⟩
  have := pos_lt ⟨i, b⟩
  simp only [rows, rowsOf] at this ⊢
  rw [show (11 * i.val + b.val) / 11 = i.val by omega, show (11 * i.val + b.val) % 11 = b.val by omega,
    sum_xor (o := hid x i) (Nat.mod_lt _ (by omega)) fun j j' => if j.testBit b then bit (leafAt g σ S n (22528 + 11 * j' + i)).2 else 0,
    ← (fills_index i).sum, cutOf_sum, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  have e : j b ≠ spot (bits spotNo x : G.Chal) ⟨i, b⟩ ↔ (index j ^^^ hid x i).testBit b := by
    rw [hid, ← index_part, ← bit_index j b, spot_part, Nat.testBit_xor, bit, bit]
    cases Nat.testBit _ _ <;> cases Nat.testBit _ _ <;> simp
  split_ifs with a a' a'
  · obtain ⟨h1, h2⟩ := h i j fun d => a (congrFun d b)
    rw [share, h2]; exact (leaf_val F co hn i j h1).2
  · exact absurd (e.1 a) a'
  · exact absurd (e.2 a') a
  · exact (cutOf_zero F).symm
theorem total_eq (hn : F.tape ≤ 64 * n) (s : (shape T z).Leaves (Word 128)) (i : Fin 11) (h : ∀ j, S (nodeAt ⟨i, j⟩) = some (s i j)) :
    ∑ j, share s (fun i j => val g ((F.ops co).leaf σ i j (s i j))) i j =
      cutOf F (∑ j ∈ range 2048, bit (leafAt g σ S n (22528 + 11 * j + i)).2) := by
  rw [← (fills_index i).sum, cutOf_sum]
  exact sum_congr rfl fun j _ => (leaf_val F co hn i j (h j)).2
theorem corrected_rowsOf (row) (x : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 2 ^ F.ℓ) (u) :
    corrected (rowsOf F row) (fun i => bits F.at' (f i.1.val), u) (bits spotNo x) =
      rowsOf F fun p => row p + bit x p • bit (f (p / 11)) := by
  funext ⟨i, b⟩
  have := pos_lt ⟨i, b⟩
  simp only [corrected, rowsOf, dif_pos] at this ⊢
  rw [show (11 * i.val + b.val) / 11 = i.val by omega]
  refine Prod.ext (funext ?_) (funext fun m => funext fun t => ?_)
  · rintro (k | k)
    · cases k
    · simp [cutOf, spot, join, bits, spotNo]
  · simp [cutOf, bit_of_lt (hf i) (show F.ℓ ≤ F.ℓ + 11 * maskNo m + t by omega)]
/-- The commitments in the order of the first hash. -/
theorem coms_eq (l : List (Array U8 32#usize)) (hl : l.length = 22528) (c : (shape T z).Leaves (Word 256))
    (h : ∀ i : Fin 11, ∀ j < 2048, dig l[2048 * i.val + j]! = (c i (bits Fin.val j)).val) :
    l.map dig = (List.finRange 11).flatMap fun i => (List.range 2048).map fun j => (c i (bits Fin.val j)).val := by
  have : ∀ k ≤ 11, (l.take (2048 * k)).map dig =
      ((List.finRange 11).take k).flatMap fun i => (List.range 2048).map fun j => (c i (bits Fin.val j)).val := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, List.take_add, List.map_append, ih (by omega), List.take_succ_eq_append_getElem (l := List.finRange 11) (by simpa), List.flatMap_append,
        List.flatMap_singleton]
      refine congrArg _ (map_range_of_get (by rw [List.length_take, List.length_drop]; omega) fun j hj => ?_)
      rw [List.getElem!_take_of_lt _ _ _ (by omega), List.getElem!_drop, List.getElem_finRange]
      exact h ⟨k, hk⟩ j hj
  have := this 11 le_rfl
  rwa [List.take_of_length_le (by omega), List.take_of_length_le (by simp)] at this
theorem val_rounds (h : ℕ) (m : ℕ → Fin 2 → K) : ∀ (k j : ℕ) (a : Fin k → List K → Fin 2 → K), j + k = z.steps.length →
    (∀ r : Fin k, a r ((talk g z h m (j + r + 1)).2.map Prod.fst) = m (j + r + 1)) →
    val g (F.chain.rounds k a (talk g z h m j).1 (talk g z h m j).2) = talk g z h m z.steps.length
  | 0, j, _, e, _ => by rw [← e]; rfl
  | k + 1, j, a, e, ha => by
    have := val_rounds h m k (j + 1) (fun r => a r.succ) (by omega) fun r => by
      simpa [add_assoc, add_comm 1] using ha r.succ
    have a0 : a 0 ((talk g z h m j).1.2 :: (talk g z h m j).2.map Prod.fst) = m (j + 1) := ha 0
    simp only [Chain.rounds, val_bind, val_pure, a0]
    rw [← this, talk, show z.steps.length - (j + 1) = k by omega, ← a0]; rfl
end VrfRefine.Rotatable
