import BlockCiphers.ShortWitnesses.Summation.PseudorandomOneTimePads
import Foundations.Prob.Predict

/-! Defines conditional key encapsulation (`Kem`), which consists of a string and a mask, together with its size
bounds and simulators. Security (`Kem.Sim.Approx`) says that for a true claim the pair is indistinguishable from a
simulation in which the mask can be recovered, and for a false claim it is pseudorandom. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

/-- N is a common bound for the number r of repetitions, the order of the field and the cost of a linear
combination of values. -/
structure Bound (r h N : ℕ) : Prop where
  two_le : 2 ≤ N
  key : r < N
  field : 2 ^ h ≤ N
  comb : h * (2 ^ h * h + 1) ≤ N

theorem Bound.bits {r h N : ℕ} (b : Bound r h N) : h ≤ N := Nat.lt_two_pow_self.le.trans b.field

theorem Bound.cube {r h n : ℕ} (two : 2 ≤ n) (key : r < n) (field : 2 ^ h ≤ n) : Bound r h (n ^ 3) := by
  have lt : h + 1 ≤ 2 ^ h := Nat.lt_two_pow_self
  have self : n ≤ n ^ 3 := Nat.le_self_pow (by decide) _
  refine ⟨by omega, key.trans_le self, field.trans self, ?_⟩
  calc h * (2 ^ h * h + 1) ≤ 2 ^ h * (2 ^ h * h + 2 ^ h) := by gcongr <;> omega
    _ = 2 ^ h * 2 ^ h * (h + 1) := by ring
    _ ≤ 2 ^ h * 2 ^ h * 2 ^ h := by gcongr
    _ = (2 ^ h) ^ 3 := by ring
    _ ≤ _ := by gcongr

theorem Sec.bound {lam s M t h : ℕ} {ε : ℝ} (sec : Sec lam s ε M t) (pos : 1 ≤ h) :
    Bound lam h ((lam * 2 ^ h) ^ 3) :=
  have ⟨key, field, _⟩ := sec.le_mul_two_pow pos
  .cube (by omega) key field

/-- The public shape. From the string T, an assignment of the coordinates X and values indexed by Q one
computes the mask in A and the selected entries. The simulators take their coins from Ξ. -/
structure Kem (lam : ℕ) (K A : Str) : Type 1 where
  T : Str
  X : Coord
  (Q Ξ : Type)
  [finQ : Fintype Q] [finite : Finite Ξ] [nonempty : Nonempty Ξ]
  op : T × (X.X → F2) × (Q → K) → A × (X.X → Key lam)

attribute [instance] Kem.finQ Kem.finite Kem.nonempty

namespace Kem

variable {lam s : ℕ} {δ δ' : ℝ} {K A : Str}

/-- Size bounds: S for the lengths, g for the number of values, and C for the circuit. -/
structure Small (σ : Kem lam K A) (S g C : ℕ) : Prop where
  len_T : len σ.T ≤ S
  card_X : Fintype.card σ.X.X ≤ S
  card_Q : Fintype.card σ.Q ≤ g
  op_circ : HasCirc σ.op C

theorem Small.mono {σ : Kem lam K A} {S S' g g' C C' : ℕ} (h : σ.Small S g C) (hS : S ≤ S') (hg : g ≤ g')
    (hC : C ≤ C') : σ.Small S' g' C' :=
  ⟨h.len_T.trans hS, h.card_X.trans hS, h.card_Q.trans hg, h.op_circ.mono hC⟩

/-- A simulator. Its string is a shift of the entries that the witness selects, and opening it gives the mask. -/
structure Sim (σ : Kem lam K A) (val : (σ.X.X → F2) → σ.Q → K) : Type where
  wit : σ.Ξ → σ.X.X → F2
  sim : σ.Ξ → (σ.X.X → Key lam) → σ.T
  mask : σ.Ξ → A
  shift : ∀ ξ, IsShift (sim ξ)
  opens : ∀ ξ Y, σ.op (sim ξ (σ.X.sel Y (wit ξ)), wit ξ, val (wit ξ)) = (mask ξ, σ.X.sel Y (wit ξ))

namespace Sim

variable {σ : Kem lam K A} {val : (σ.X.X → F2) → σ.Q → K} (S : σ.Sim val)

/-- The string and the mask that the simulator outputs. -/
noncomputable def run (Y : σ.X.Mat lam) (ξ : σ.Ξ) : σ.T × A := (S.sim ξ (σ.X.sel Y (S.wit ξ)), S.mask ξ)

/-- For a true claim the simulated encryption of a, for a false claim a uniform string. -/
noncomputable def pick (good : Prop) [Decidable good] (Y : σ.X.Mat lam) (a : A) (p : σ.Ξ × σ.T × A) : σ.T × A :=
  if good then S.run Y p.1 + (0, a) else p.2

variable {Ω : Type} [Finite Ω] [Nonempty Ω] {good : Prop} {Y : σ.X.Mat lam} {Z : Ω → σ.T × A}

/-- For a true claim Z is indistinguishable from the simulation; for a false claim it is pseudorandom. -/
structure Approx (s : ℕ) (δ : ℝ) (good : Prop) (Y : σ.X.Mat lam) (Z : Ω → σ.T × A) : Prop where
  right : good → law Z ≈[s, δ] law (S.run Y)
  wrong : ¬good → Pseudorandom s δ Z

variable {S}

theorem Approx.mono (h : S.Approx s δ good Y Z) (hδ : δ ≤ δ') : S.Approx s δ' good Y Z :=
  ⟨fun g => (h.right g).mono le_rfl hδ, fun g => (h.wrong g).mono le_rfl hδ⟩

theorem Approx.pick [Decidable good] (h : S.Approx s δ good Y Z) (a : A) :
    (law fun ω => Z ω + (0, a)) ≈[s, δ] law (S.pick good Y a) := by
  unfold Sim.pick
  split_ifs with g
  · rw [law_fst fun ξ => S.run Y ξ + (0, a)]
    exact (h.right g).map_shift (f := fun z => z + (0, a)) (by fun_prop)
  · rw [law_snd fun u : σ.T × A => u]
    simpa only [add_comm, Pseudorandom, law_id] using (h.wrong g).const_add (0, a)

end Sim

end Kem

end Pke.Kdm
