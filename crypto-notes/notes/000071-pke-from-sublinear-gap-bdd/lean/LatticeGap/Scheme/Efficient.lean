import LatticeGap.Sampling.Residues
import LatticeGap.Statements
/-! # The scheme runs in polynomial time (Section 7.3) -/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Matrix Real

variable {α : Type} {e : α → Tree} {n N : α → ℕ} {q : ∀ a, Modulus (n a)} {μ : α → F2}

@[ptime] theorem papprox_noise (hn : PTime e n) (hq : PTime e q) : PApprox e fun a => noise (n a) (q a).val := by
  simpa only [Rat.cast_zero, noise] using
    (papprox_floorGaussian_residue hq (.const 0) (pwidth_width hn (btime_modulus hq))).iid (.fin (ptime_side hn))

@[ptime] theorem papprox_alice {A : ∀ a, Mat (n a) (q a).val} (hn : PTime e n) (hq : PTime e q) (hA : PTime e A) :
    PApprox e fun a => alice (A a) := by
  unfold alice
  polytime

/-- Bob's number `c`, given the inner product `x`. -/
private theorem papprox_phase {x : α → ℕ} (hn : PTime e n) (hN : BTime e N) (hx : BTime e x) (hμ : PTime e μ) :
    PApprox e fun a => floorGaussian 256 (256 * (x a / N a + (μ a).val / 2)) (256 * (width (n a) (N a) / √(N a))) :=
  (papprox_floorGaussian_byte (c := fun a => 256 * (x a / N a + (μ a).val / 2)) (by polytime)
    (((pwidth_width hn hN).div_sqrt hN).nat_mul (.const 256))).congr fun a => by push_cast; rfl

@[ptime] theorem papprox_bob {A : ∀ a, Mat (n a) (q a).val} {b : ∀ a, Vec (n a) (q a).val} (hn : PTime e n)
    (hq : PTime e q) (hA : PTime e A) (hb : PTime e b) (hμ : PTime e μ) : PApprox e fun a => bob (A a) (b a) (μ a) := by
  refine (papprox_noise hn hq).bind ((papprox_noise hn.weaken hq.weaken).bind (.map
    (papprox_phase hn.weaken.weaken (btime_modulus hq).weaken.weaken ?_ hμ.weaken.weaken) (by polytime)))
  change PTime _ fun p : Σ p : Σ a, Vec (n a) (q a).val, Vec (n p.1) (q p.1).val => b p.1.1 ⬝ᵥ p.2
  polytime

/-! Encryption reads its modulus from the key, so it has to work for every number. -/

/-- Bob's half of an exchange, on vectors as they are written down. -/
private def bobWritten {n : ℕ} (q : ℕ) (A : Fin (side n) → Row n) (b : Row n) (μ : F2) : Law (Row n × ZMod 256) :=
  (bob (.of fun i => read q (A i)) (read q b) μ).map fun (u, c) => (write u, c)

variable {A : ∀ a, Fin (side (n a)) → Row (n a)} {b : ∀ a, Row (n a)}

private theorem papprox_bobWritten_of_neZero [∀ a, NeZero (N a)] (hn : PTime e n) (hN : BTime e N) (hA : PTime e A)
    (hb : PTime e b) (hμ : PTime e μ) : PApprox e fun a => bobWritten (N a) (A a) (b a) (μ a) := by
  have entry := papprox_floorGaussian hN (.const 0) (pwidth_width hn hN)
  have draw := entry.iid (.fin (ptime_side hn))
  refine PApprox.congr (draw.bind (f := fun a f =>
    (((floorGaussian (N a) (0 : ℚ) (width (n a) (N a))).map Binary.mk).iid (Fin (side (n a)))).bind fun r =>
      (floorGaussian 256 (256 * ((∑ j, ((b a j).val : ZMod (N a)) * (r j).val).val / N a + (μ a).val / 2))
        (256 * (width (n a) (N a) / √(N a)))).map fun c =>
          (fun i => Binary.mk ((f i).val + ∑ j, ((A a j i).val : ZMod (N a)) * (r j).val).val, c))
    ((draw.pull _ ptree_ext).bind (.map (papprox_phase hn.weaken.weaken hN.weaken.weaken (by polytime) hμ.weaken.weaken)
      (by polytime)))) fun a => ?_
  rw [Rat.cast_zero, Law.iid, Law.pi_map]
  rfl

private theorem papprox_bobWritten (hn : PTime e n) (hN : BTime e N) (hA : PTime e A) (hb : PTime e b)
    (hμ : PTime e μ) : PApprox e fun a => bobWritten (N a) (A a) (b a) (μ a) := by
  refine (PApprox.ite (c := fun a => N a = 0) (by polytime)
    ((papprox_phase hn (.const 0) (.const 0) hμ).map (f := fun a c => ((fun _ => ⟨0⟩ : Row (n a)), c)) (by polytime))
    (papprox_bobWritten_of_neZero (N := fun a => N a - 1 + 1) hn (by polytime) hA hb hμ)).congr fun a => ?_
  split_ifs with zero
  · have none : noise (n a) 0 = .pure 0 := by
      rw [noise, floorGaussian, lawMod, dite_eq_right (by simp)]
      exact Law.pi_pure _
    rw [zero]
    simp only [bobWritten, bob, none, Law.pure_bind, dotProduct_zero, mulVec_zero, add_zero, Law.map_map]
    rfl
  · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero zero)]

/-- The inner product of two written vectors. -/
private theorem val_dotProduct_read {n : ℕ} (q : ℕ) (s u : Row n) :
    (read q s ⬝ᵥ read q u).val = (∑ i, (s i).val * (u i).val) % q := by
  rw [← ZMod.val_natCast]
  push_cast
  rfl

theorem scheme_is_efficient : SchemeIsEfficient := fun P => by
  refine ⟨nearlySamplable_iff.2 ?_, nearlySamplable_iff.2 ?_, efficient_iff.2 ?_⟩
  · exact papprox_bind_modulus P (n := Prod.fst)
      (junk := fun _ => ((⟨0⟩, fun _ _ => ⟨0⟩, fun _ _ => ⟨0⟩), ⟨0⟩, fun _ _ => ⟨0⟩))
      (by polytime) (by polytime) (by polytime) (by polytime)
  · change PApprox enc fun x : Σ p : ℕ × ℕ, PublicKey p.1 p.2 × F2 =>
      Law.pi fun j => bobWritten x.2.1.1.val x.2.1.2.1 (x.2.1.2.2 j) x.2.2
    polytime [papprox_bobWritten]
  · simp only [scheme, Function.uncurry, votesOne, val_dotProduct_read, Int.fract]
    polytime

end LatticeGap
