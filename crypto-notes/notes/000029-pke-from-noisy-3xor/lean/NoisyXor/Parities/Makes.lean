import Shared.Cryptography.ExtraGates.Probabilistic

/-! # Making one kind of sample from another

The reduction turns samples of the predicate into parities, parities into a block of the key, and blocks into the key.
This file keeps the accounts for such steps: the number of samples used, the size of the circuit and the statistical
error. -/

noncomputable section
namespace NoisyXor.Parities
open Complexity Cryptography Fintype

variable {G : GateSet} {K α β γ ι : Type} [Bits α] [Bits β] [Bits γ] [Fintype ι] {m s t τ : ℕ} {δ δ' : ℝ}

/-- Every map between short strings is a lookup in a table. -/
theorem table_size [Faithful α] [Fintype α] (hα : len α ≤ τ) (hβ : len β ≤ τ) :
    card α * (len α + 2 * len β) ≤ 3 * (2 ^ τ) ^ 2 := by
  have : τ < 2 ^ τ := Nat.lt_two_pow_self
  calc _ ≤ 2 ^ τ * (3 * 2 ^ τ) := Nat.mul_le_mul (card_le_two_pow_len.trans (Nat.pow_le_pow_right two_pos hα)) (by omega)
    _ = _ := by ring

/-- For every good key `x`, one probabilistic circuit of size `s` turns `m` samples of `source x` into a sample of
`target x`, up to the error `δ`. -/
def Makes (G : GateSet) (good : K → Prop) (source : K → Law α) (target : K → Law β) (m s : ℕ) (δ : ℝ) : Prop :=
  ∃ R : (Fin m → α) → Law β, HasProbCirc G R s ∧ ∀ x, good x → Close δ (((source x).iid (Fin m)).bind R) (target x)

namespace Makes
variable {good : K → Prop} {source : K → Law α} {target target' : K → Law β}

theorem mono (h : Makes G good source target m s δ) (hs : s ≤ t) (hδ : δ ≤ δ') : Makes G good source target m t δ' :=
  let ⟨R, circuit, close⟩ := h; ⟨R, circuit.mono hs, fun x hx => (close x hx).mono hδ⟩

theorem congr (h : Makes G good source target m s δ) (same : ∀ x, good x → target x = target' x) :
    Makes G good source target' m s δ :=
  let ⟨R, circuit, close⟩ := h; ⟨R, circuit, fun x hx => same x hx ▸ close x hx⟩

theorem close (h : Makes G good source target m s δ) (near : ∀ x, good x → Close δ' (target x) (target' x)) :
    Makes G good source target' m s (δ + δ') :=
  let ⟨R, circuit, close⟩ := h; ⟨R, circuit, fun x hx => (close x hx).trans (near x hx)⟩

theorem bind {k : β → Law γ} (h : Makes G good source target m s δ) (hk : HasProbCirc G k t) :
    Makes G good source (fun x => (target x).bind k) m (s + t) δ :=
  let ⟨_, circuit, close⟩ := h; ⟨_, circuit.comp hk, fun x hx => (close x hx).bind_left k⟩

/-- Independent targets are made from separate samples. -/
theorem pi {target : ι → K → Law β} (h : ∀ i, Makes G good source (target i) m s δ) :
    Makes G good source (fun x => Law.pi (target · x)) (card ι * m) (card ι * s) (card ι * δ) := by
  choose R circuit close using h
  have e : ι × Fin m ≃ Fin (card ι * m) := equivFinOfCardEq (by simp)
  refine ⟨fun seen => Law.pi fun i => R i fun j => seen (e (i, j)),
    .pi fun i => (circuit i).comp_proj (by fun_prop), fun x hx => ?_⟩
  have split : (((source x).iid (Fin (card ι * m))).map fun seen p => seen (e p)) =
      (Law.pi fun _ : ι => (source x).iid (Fin m)).map fun seen p => seen p.1 p.2 :=
    (Law.pi_map_comp (fun _ => source x) e.injective).trans (Law.pi_uncurry _)
  have all := Close.pi fun i => close i x hx
  rw [Law.pi_bind, Finset.sum_const, nsmul_eq_mul] at all
  have same := congrArg (·.bind fun seen => Law.pi fun i => R i fun j => seen (i, j)) split
  simp only [Law.map_bind] at same
  rw [same]
  exact all

theorem iid (h : Makes G good source target m s δ) (n : ℕ) :
    Makes G good source (fun x => (target x).iid (Fin n)) (n * m) (n * s) (n * δ) := by
  simpa using pi fun _ : Fin n => h

end Makes
end NoisyXor.Parities
