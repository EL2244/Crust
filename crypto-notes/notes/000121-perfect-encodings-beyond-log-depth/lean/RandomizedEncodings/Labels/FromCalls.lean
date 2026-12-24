import RandomizedEncodings.Calls.Kinds

/-! # From calls back to the paper's pairs

The proof treats a label as a function of the state. Its pair `(α, β)` is read off from the values at two states, so the
two views differ by one layer of gates at each end of the encoder. -/

noncomputable section

namespace RandomizedEncodings

open Complexity

variable {Y κ ρ : Type} {m m' n D : ℕ} {ψ : Fin m → Y → F2}

theorem labels_mem (ψ : Fin m → Y → F2) (pairs : Fin m → F2 × F2) : labels ψ pairs ∈ calls fun i => label (ψ i) :=
  fun i => comp_mem_lookup (ψ i) fun c => (pairs i).1 * c + (pairs i).2

/-- An encoding of labels by labels, written with pairs, once its results and coins have been numbered. -/
def IsEncoding.toPairs {φ : κ → Y → F2} {E : Encoder Y (Fin m) ρ κ} {d : Y → (κ → F2) → Fin m → F2}
    (h : IsEncoding (calls fun i => label (ψ i)) (calls fun j => label (φ j)) E d) (result : Fin m' ≃ κ)
    (coin : ρ ≃ Fin (m' - m)) : LabelEncoding ψ fun j => φ (result j) :=
  let new (x : (Fin m → F2 × F2) × (Fin (m' - m) → F2)) (j : Fin m') (y : Y) :=
    E (labels ψ x.1) (fun c => x.2 (coin c)) y (result j)
  let encoder x j := (slope (φ (result j)) (new x j), table (φ (result j)) (new x j) 0)
  have same (x y) : (fun j => labels (fun j => φ (result j)) (encoder x) y (result.symm j)) =
      E (labels ψ x.1) (fun c => x.2 (coin c)) y := funext fun j =>
    (label_eq (h.mem _ (labels_mem ψ x.1) (fun c => x.2 (coin c)) (result (result.symm j))) y).symm.trans (by simp)
  { le := by simpa [← Nat.card_congr result] using Nat.le.intro h.card_coins
    encoder := encoder
    decoder y w := d y fun j => w (result.symm j)
    correct y pairs r := by rw [same, h.correct _ (labels_mem ψ pairs)]
    injective y pairs r r' e := by
      have := h.injective _ (labels_mem ψ pairs) y _ _
        ((same (pairs, r) y).symm.trans ((funext fun j => congrFun e _).trans (same (pairs, r') y)))
      exact funext fun c => by simpa using congrFun this (coin.symm c) }

theorem EncodedBy.replaceable {S : Set (Y → F2)} (h : EncodedBy (calls fun i => label (ψ i)) (labelsOf S) n D D) :
    Replaceable ψ S n (D + 2) := by
  obtain ⟨κ, _, C, hn, hC, ρ, _, E, d, h, hE, hd⟩ := h
  have hC : ∀ j, ∃ φ ∈ S, label φ = C j := hC
  choose φ hφ e using hC
  obtain rfl : (fun j => label (φ j)) = C := funext e
  obtain ⟨result⟩ : Nonempty (Fin (Nat.card κ) ≃ κ) := Finite.card_eq.1 (Nat.card_fin _)
  obtain ⟨coin⟩ : Nonempty (ρ ≃ Fin (Nat.card κ - m)) := Finite.card_eq.1 <| by
    have := h.card_coins
    rw [Nat.card_fin] at this ⊢
    omega
  refine ⟨_, hn, _, h.toPairs result coin, fun w => d fun j => w (result.symm j), fun j => hφ _, fun _ => rfl, ?_, ?_⟩
  · let X := (Fin m → F2 × F2) × (Fin (Nat.card κ - m) → F2)
    have old (y i) : HasDepth (Set.range (bit (α := X))) 1 fun x => labels ψ x.1 y i :=
      HasDepth.gate (d := 0) (f := fun x : X => (x.1 i).1) (g := fun x : X => (x.1 i).2) (fun α β => α * ψ i y + β)
        (.input ⟨Sum.inl ⟨i, Sum.inl ()⟩, rfl⟩) (.input ⟨Sum.inl ⟨i, Sum.inr ()⟩, rfl⟩)
    have new := hE.apply (r := fun (x : X) c => x.2 (coin c)) old fun c => .input ⟨Sum.inr ⟨coin c, ()⟩, rfl⟩
    rintro ⟨j, _ | _⟩
    · exact (HasDepth.slope (φ (result j)) fun y => new y (result j)).mono (by omega)
    · exact (HasDepth.table (φ (result j)) (fun y => new y (result j)) 0).mono (by omega)
  · rintro ⟨i, _⟩
    exact (hd.apply (e := 0) (S := Set.range (bit (α := Fin (Nat.card κ) → F2))) (a := fun w j => w (result.symm j))
      (fun j => .input ⟨⟨result.symm j, ()⟩, rfl⟩) i).mono (by omega)

end RandomizedEncodings
