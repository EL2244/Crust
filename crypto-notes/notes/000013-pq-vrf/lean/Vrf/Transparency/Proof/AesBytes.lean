import Vrf.Transparency.Statement.AesKeys
import Vrf.Transparency.Proof.Keyed
import Vrf.Math.GF
/-! The byte operations in K follow those on bytes, and have the stated degrees. -/
noncomputable section
namespace Vrf.Transparency.Aes
open Vrf.Vole Nets Function Finset
open Faest hiding Block roundKey
variable {K : Type} [Field K] [Algebra F2 K]
theorem byteBits_inj : Injective byteBits := fun a b h => by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  refine congrArg _ (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
  have := congrFun h ⟨i, hi⟩
  simp only [byteBits] at this
  revert this; cases a.getLsbD i <;> cases b.getLsbD i <;> decide
theorem byteBits_surj (x : Fin 8 → F2) : ∃ b, byteBits b = x :=
  ⟨_, funext fun j => (blockBits_bytes (spelled.symm fun p => x p.2) (0, j)).symm.trans
    (congrFun (spelled.apply_symm_apply fun p => x p.2) (0, j))⟩
theorem known_inj : Injective (known (K := K)) := fun _ _ h =>
  byteBits_inj (funext fun j => (algebraMap F2 K).injective (congrFun h j))
theorem known_add (a b : B8) : (known a + known b : By K) = known (a + b) := funext fun j => by simp [known, byteBits_add]
theorem known_zero : (known 0 : By K) = 0 := funext fun j => by simp [known, show byteBits 0 j = 0 by revert j; decide]
theorem known_eq_zero {a : B8} : (known a : By K) = 0 ↔ a = 0 := by rw [← known_zero, known_inj.eq_iff]
theorem split_byte : ∀ a < 256, byte a = (List.finRange 8).foldr (fun i s => (if byteBits (byte a) i = 1 then unit i else 0) + s) 0 := by
  decide +kernel
theorem additive (φ : B8 → F2) (h : ∀ a b, φ (a + b) = φ a + φ b) (a : B8) : φ a = ∑ i, byteBits a i * φ (unit i) := by
  have z : φ 0 = 0 := by have := h 0 0; rw [GF.add_zero] at this; exact left_eq_add.1 this
  have t : ∀ (c : F2) u, φ (if c = 1 then u else 0) = c * φ u := fun c u => by
    obtain rfl | rfl : c = 0 ∨ c = 1 := by revert c; decide
    all_goals simp [z]
  obtain ⟨n, hn, rfl⟩ := Enc.byte_surj a
  conv_lhs => rw [split_byte n hn]
  simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, List.foldr, h, z, t, Fin.sum_univ_succ, Fin.sum_univ_zero]
theorem bmap_known {f : B8 → B8} (h : ∀ a b, f (a + b) = f a + f b) (a : B8) : bmap f (known a : By K) = known (f a) :=
  funext fun o => by
    simp only [bmap, known, ← map_mul, ← map_sum]
    rw [← additive (fun a => byteBits (f a) o) fun a b => by rw [h, byteBits_add]]
theorem bmul_known (a b : B8) : bmul (known a : By K) (known b) = known (a * b) := funext fun o => by
  simp only [bmul, known, ← map_mul, ← map_sum]
  rw [additive (fun a => byteBits (a * b) o) (fun a c => by rw [GF.add_mul, byteBits_add]) a]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [additive (fun b => byteBits (unit i * b) o) (fun a c => by rw [GF.mul_add, byteBits_add]) b, mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc ..
theorem smap_known {f : (Fin 16 → B8) → Fin 16 → B8} (h : ∀ a b, f (a + b) = f a + f b) (s : Fin 16 → B8) :
    smap f (known ∘ s : Bytes K) = known ∘ f s := by
  funext p o
  simp only [smap, known, comp, ← map_mul, ← map_sum]
  let φ : (Fin 16 → Math.Gf 8) →+ F2 := .mk' (fun s => byteBits (f s p) o) fun a b => by
    rw [← byteBits_add]; exact congrArg (byteBits · o) (congrFun (h a b) p)
  have : φ s = ∑ q, φ (Pi.single q (s q)) := by
    rw [← map_sum]; exact congrArg φ (univ_sum_single (M := fun _ : Fin 16 => Math.Gf 8) s).symm
  refine congrArg _ (Eq.trans (sum_congr rfl fun q _ => ?_) this.symm)
  rw [additive (fun b => φ (Pi.single (M := fun _ => Math.Gf 8) q b)) (fun a b => by
    rw [← map_add]; exact congrArg φ (Pi.single_add (f := fun _ => Math.Gf 8) q a b)) (s q)]
  refine sum_congr rfl fun i _ => congrArg (fun y : Fin 16 → B8 => byteBits (s q) i * byteBits (f y p) o) (funext fun q' => ?_)
  exact (Pi.single_apply (M := Math.Gf 8) q (unit i) q').symm
theorem frob_known (n : ℕ) (a : B8) : frob n (known a : By K) = known ((fun b => b * b)^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [frob, iterate_succ_apply, bmap_known (by grind), iterate_succ_apply]; exact ih _
theorem binv_known (a : B8) : binv (known a : By K) = known (a ^ 254) := by
  simp only [binv, frob_known, bmul_known, iterate_succ_apply, iterate_zero_apply]
  refine congrArg known ?_
  grind
theorem half_known (a b : B8) : half (known a : By K) (known b) = known (a * a * b + a) := by
  simp only [half, frob_known, bmul_known, known_add, iterate_succ_apply, iterate_zero_apply]
theorem norm_known {c : Fin 4 → F2} {ν : B8} (h : norm (K := F2) c = byteBits ν) : norm (Lists.inK K c) = known ν :=
  funext fun o => by
    rw [known, ← h]; simp [norm, known]

/-! ## Facts on bytes -/
theorem inv_facts : ∀ n < 256, let a := byte n; (a = 0 ∨ a * Enc.inv8 a = 1) ∧ a * a * Enc.inv8 a + a = 0 ∧
    Enc.inv8 a * Enc.inv8 a * a + Enc.inv8 a = 0 ∧ a * a * (sixteenth a * Enc.inv8 (a * sixteenth a)) + a = 0 ∧
    ∃ c : Fin 4 → F2, norm (K := F2) c = byteBits (Enc.inv8 (a * sixteenth a)) := by
  simp only [norm, known, Algebra.algebraMap_self, RingHom.id_apply]
  decide +kernel
theorem inv_all (a : B8) : (a = 0 ∨ a * a ^ 254 = 1) ∧ a * a * a ^ 254 + a = 0 ∧ a ^ 254 * a ^ 254 * a + a ^ 254 = 0 ∧
    a * a * (sixteenth a * (a * sixteenth a) ^ 254) + a = 0 ∧
    ∃ c : Fin 4 → F2, norm (K := F2) c = byteBits ((a * sixteenth a) ^ 254) := by
  obtain ⟨n, hn, rfl⟩ := Enc.byte_surj a
  simp only [Enc.pow254]; exact inv_facts n hn
theorem inv_inv (a : B8) : (a ^ 254) ^ 254 = a := by rw [Enc.pow254, Enc.pow254, Enc.inv8_inv8]
theorem of_half {a v : B8} (h : a * a * v + a = 0) (z : a = 0 → v = 0) : v = a ^ 254 := by
  rcases (inv_all a).1 with rfl | e
  · rw [z rfl]; decide
  · generalize a ^ 254 = u at e; grind
theorem of_halves {a v : B8} (h : a * a * v + a = 0) (g : v * v * a + v = 0) : v = a ^ 254 :=
  of_half h fun z => by subst z; grind
theorem aff_add (a b : B8) : aff (a + b) = aff a + aff b := by
  have : ∀ (a : B8) j, byteBits (aff a) j = byteBits a j + byteBits a (j + 4) + byteBits a (j + 5) + byteBits a (j + 6) +
      byteBits a (j + 7) := fun a => by
    obtain ⟨n, hn, rfl⟩ := Enc.byte_surj a
    revert n; decide +kernel
  exact byteBits_inj (funext fun j => by simp only [this, byteBits_add]; ring)
theorem aff_zero (a : B8) : aff a = 0 → a = 0 := by
  obtain ⟨n, hn, rfl⟩ := Enc.byte_surj a
  revert n; decide +kernel
theorem linear_add (m : Bool) (a b : Fin 16 → B8) : linear m (a + b) = linear m a + linear m b := by
  funext i; cases m <;> simp only [linear, Pi.add_apply, aff_add, if_true, Bool.false_eq_true, if_false]
  grind
theorem linear_bij (m : Bool) : Bijective (linear m) := by
  have : Finite B8 := inferInstanceAs (Finite (Math.Gf 8))
  refine Finite.injective_iff_bijective.1 fun a b h => ?_
  have key : ∀ s, (∀ i, linear m s i = 0) → ∀ i, s i = 0 := fun s h i => by
    have e : i = 5 * (13 * i) := by revert i; decide
    rw [e]; refine aff_zero _ ?_
    cases m
    · exact h _
    generalize 13 * i = i
    have three : byte 3 = byte 2 + 1 := by decide
    have h0 := h (below i 0); have h1 := h (below i 1); have h2 := h (below i 2); have h3 := h (below i 3)
    have b : ∀ s t, below (below i s) t = below i (s + t) := fun s t => by simp only [below]; congr 1; omega
    have b4 : ∀ s, below i (s + 4) = below i s := fun s => by simp only [below]; congr 1; omega
    have b0 : below i 0 = i := by simp only [below]; apply Fin.ext; simp; omega
    simp only [linear, if_true, b, three, Nat.reduceAdd, b4 0, b4 1, b4 2, b0] at h0 h1 h2 h3
    generalize byte 2 = w at *
    grind
  funext i
  have := key (a + b) (fun i => by rw [linear_add, h]; exact GF.add_self _) i
  have e : a i + b i = 0 := this
  grind

/-! ## Degrees -/
def Deg (d : ℕ) (s : K → By K) : Prop := ∀ o, Math.Sumcheck.IsPoly d fun t => s t o
variable {d e : ℕ} {s s' : K → By K}
theorem Deg.mono (h : Deg d s) (l : d ≤ e) : Deg e s := fun o => (h o).mono l
theorem Deg.const (d) (c : By K) : Deg d fun _ => c := fun _ => .const _ _
theorem Deg.add (h : Deg d s) (g : Deg d s') : Deg d fun t => s t + s' t := fun o => (h o).add (g o)
theorem Deg.bmul (h : Deg d s) (g : Deg e s') : Deg (d + e) fun t => bmul (s t) (s' t) := fun _ =>
  .sum _ fun i _ => .sum _ fun j _ => ((h i).mul (g j)).mul (.const 0 _)
theorem Deg.bmap (h : Deg d s) (f) : Deg d fun t => bmap f (s t) := fun _ => .sum _ fun i _ => (h i).mul (.const 0 _)
theorem Deg.frob (h : Deg d s) (n) : Deg d fun t => frob n (s t) := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [Aes.frob, iterate_succ_apply']; exact ih.bmap _
theorem Deg.binv (h : Deg d s) : Deg (7 * d) fun t => binv (s t) :=
  have x := h.bmul (h.frob 1)
  (((x.bmul (x.frob 2)).bmul ((h.bmul (x.frob 1)).frob 4)).frob 1).mono (by omega)
theorem Deg.half (h : Deg d s) (g : Deg e s') : Deg (d + e) fun t => half (s t) (s' t) :=
  ((h.frob 1).bmul g).add (h.mono (by omega))
theorem deg_smap {S : K → Bytes K} (h : ∀ p, Deg d (S · p)) (f) (p) : Deg d fun t => smap f (S t) p := fun _ =>
  .sum _ fun q _ => .sum _ fun i _ => (h q i).mul (.const 0 _)
end Vrf.Transparency.Aes
