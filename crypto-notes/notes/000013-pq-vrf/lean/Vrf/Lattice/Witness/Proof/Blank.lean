import Vrf.Lattice.Proof.Bytes.Main
/-! # The zero key and the zero body -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common
variable {P : Params} {α β : Type}

theorem le_zeros (n : ℕ) : le (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, le_cons, ih]; rfl
theorem keyOk_zeros (h : 0 < P.q) : KeyOk P (List.replicate (P.offset 7) 0) := ⟨List.length_replicate, fun i hi n _ => by
  have := P.L1.q_pos; have := P.L2.q_pos
  simp only [readT, unpack, List.drop_replicate, le_zeros, Nat.zero_div, Nat.zero_mod]
  interval_cases i <;> simpa [Params.layers]⟩
/-- Reading from 0 leaves 0, and the value meets `p`. -/
def Rests (p : α → Prop) (m : StateM ℕ α) : Prop := p (m 0).1 ∧ (m 0).2 = 0
theorem Rests.bind {p : α → Prop} {p' : β → Prop} {m : StateM ℕ α} {f : α → StateM ℕ β} (h : Rests p m)
    (h' : ∀ a, p a → Rests p' (f a)) : Rests p' (m >>= f) := by
  have e : (m >>= f) 0 = f (m 0).1 (m 0).2 := rfl
  unfold Rests; rw [e, h.2]; exact h' _ h.1
theorem rests_read {f : Table} (h : 0 < f.getD 0 0) : Rests (· = 0) f.read := by
  have e : f.find 0 = 0 := f.find_eq (by simp [Table.below]) (by simpa [Table.below] using h)
  exact ⟨e, by simp [Table.read_snd, Table.read_fst, e]⟩
theorem rests_inOrder {n : ℕ} {p : α → Prop} {f : Fin n → StateM ℕ α} (h : ∀ i, Rests p (f i)) :
    Rests (fun v => ∀ i, p (v i)) (inOrder n f) := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, rfl⟩
  | succ n ih => exact (h 0).bind fun a ha => (ih fun i => h i.succ).bind fun v hv => ⟨fun i => Fin.cases ha hv i, rfl⟩
theorem rests_eachCoef {n : ℕ} {f : Fin n → Fin 256 → StateM ℕ ℤ} (h : ∀ i k, Rests (fun _ => True) (f i k)) :
    Rests (fun _ => True) (eachCoef n f) := ⟨trivial, (rests_inOrder fun i => rests_inOrder (h i)).2⟩
theorem rests_hinted (δ ℓ n : ℕ) (d W u) : Rests (fun _ => True) (hinted δ (ℓ := ℓ) (n := n) d W u) :=
  rests_eachCoef fun i k => by
    split_ifs with b
    · exact (rests_read (getD_hintTable_pos b two_pos)).bind fun _ _ => ⟨trivial, rfl⟩
    · exact ⟨trivial, rfl⟩
theorem rests_foldlM {f : β → α → StateM ℕ β} (h : ∀ b a, Rests (fun _ => True) (f b a)) (l : List α) (b : β) :
    Rests (fun _ => True) (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact ⟨trivial, rfl⟩
  | cons a l ih => rw [List.foldlM_cons]; exact (h b a).bind fun _ _ => ih _
theorem rests_digits (M : Masked) {n : ℕ} (φ : Blocks M.ℓ n) : Rests (fun _ => True) (M.digits (hinted M.step) φ) :=
  (rests_foldlM (fun _ _ => (rests_hinted ..).bind fun _ _ => ⟨trivial, rfl⟩) _ _).bind fun _ _ =>
    (rests_hinted ..).bind fun _ _ => ⟨trivial, rfl⟩
theorem decode_zeros (K : Head P) (n : ℕ) : (decode P.tables K (List.replicate n 0)).2 = 0 ∧
    ∀ j, (decode P.tables K (List.replicate n 0)).1.1 j = -8 := by
  unfold decode; rw [le_zeros]
  refine And.symm (Rests.bind (p' := fun r : (Fin P.T → ℤ) × Vec P.n0 × Vec P.n2 => ∀ j, r.1 j = -8)
    (rests_inOrder (p := (· = -8)) fun _ => ?_) fun c hc => ?_)
  · have h : Rests _ P.tables.c.read := rests_read (getD_gaussTable_pos _ (Nat.succ_pos _))
    exact ⟨congrArg (fun s : ℕ => (s : ℤ) - 8) h.1, h.2⟩
  refine Rests.bind (p := fun _ => True) ?_ fun z _ => ?_
  · refine rests_eachCoef fun _ _ => ?_
    exact ⟨trivial, (rests_read (getD_gaussTable_pos _ (Nat.succ_pos _))).2⟩
  refine Rests.bind (p := fun _ => True) ?_ fun _ _ => by exact ⟨hc, rfl⟩
  exact (rests_digits ..).bind fun _ _ => rests_digits ..
theorem claims_sets : ∀ P ∈ [cat1, cat3, cat5, tight], ClaimOk P (List.replicate P.longest 1) ∧ ClaimOk P (List.replicate P.longest 2) ∧
    digits P (centres P (List.replicate P.longest 1)) ≠ digits P (centres P (List.replicate P.longest 2)) := by decide +kernel
end Vrf.Lattice.Witness
