import LearningDnf.Identity.Merge
import LearningDnf.Identity.Teams

/-! # What one team does for the referee

Let the referee know a bit σ. If its view ignores some team, then σ times a lookup is again a lookup as far as that team is
concerned. So the team's merge hands this product to the referee, up to a remainder. -/

noncomputable section
namespace LearningDnf.Identity
open Pke Finset Function

variable {K f T μ a : ℕ} {R B : Type} [Fintype B] (M : Merge (Fin K) (V f) B (V f) (V μ) a) (τ : Teams R B f T)

/-- The number of entries of a table that is indexed by one pointer and the blocks of one team. -/
def entries (B : Type) [Fintype B] (f : ℕ) : ℕ := 2 ^ ((Fintype.card B + 1) * f)

/-- Team r writes σ times lookup k as the sum of the pieces z i and a remainder. -/
structure Served (r : R) (s : ℕ) (σ : Quantity K f T) (k : Fin K) (z : M.Piece → Quantity K f T) : Prop where
  circuit : ∀ i q y, HasCirc (fun S => z i S q y) (entries B f * (s + 3))
  determined : ∀ i S y q q', (∀ u, σ S q (τ.replace r y u) = σ S q' (τ.replace r y u)) →
    M.digest (τ.team r y) q = M.digest (τ.team r y) q' → M.extra i (τ.team r y) q = M.extra i (τ.team r y) q' →
    z i S q y = z i S q' y
  remainder : ∀ S q, IsCylinderSum (Fintype.card B * 2 ^ a) fun y => σ S q y * S k (q k) y + ∑ i, z i S q y

theorem exists_served [Nonempty B] (r : R) {s : ℕ} {σ : Quantity K f T} (circuit : ∀ q y, HasCirc (fun S => σ S q y) s)
    (k : Fin K) : ∃ z, Served M τ r s σ k z := by
  classical
  obtain ⟨w, hw⟩ := M.exists_weights k
  refine ⟨fun i S q y => ∑ p : V f × (B → V f), σ S q (τ.replace r y p.2) * S k p.1 (τ.replace r y p.2) *
    w p i (τ.team r y) (M.extra i (τ.team r y) q) (M.digest (τ.team r y) q), fun i q y => ?_, ?_, fun S q => ?_⟩
  · have entry (p : V f) (y : Fin T → V f) : HasCirc (fun S : Fin K → V f → (Fin T → V f) → F2 => S k p y) 0 :=
      IsProj.hasCirc (by fun_prop)
    refine (HasCirc.sum univ fun (p : V f × (B → V f)) _ =>
      ((circuit q _).mul (entry p.1 _)).mul ((IsProj.const _).hasCirc (s := 0))).mono (Nat.mul_le_mul ?_ (by simp))
    simp [entries, add_mul, pow_add, pow_mul, mul_comm]
  · intro i S y q q' known digest extra
    simp only [known, digest, extra]
  · refine (IsCylinderSum.of_part (τ.distinct r) (τ.ignores r)
      fun fill => hw (fun p => σ S q (fill p.2) * S k p.1 (fill p.2)) q).congr fun y => ?_
    simp only [τ.replace_self]
    rfl

/-- The factor by which a round makes the circuits larger. -/
def roundSize (K : ℕ) (B : Type) [Fintype B] (f : ℕ) : ℕ := 2 ^ (3 * K + 4) * entries B f

theorem roundSize_pos : 0 < roundSize K B f := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)

private theorem size_le {X s : ℕ} (X_pos : 0 < X) (s_pos : 0 < s) :
    2 * (2 ^ K * 2 ^ K) * (1 + (K + K) + 2) + (s + (K * (X * (s + 3)) + K * (X * 3))) ≤ 2 ^ (3 * K + 4) * X * s := by
  have K_lt : K < 2 ^ K := Nat.lt_two_pow_self
  rw [show 2 ^ (3 * K + 4) * X * s = 16 * (2 ^ K * 2 ^ K * 2 ^ K * (X * s)) by
    rw [show 3 * K = K + K + K by omega, pow_add, pow_add, pow_add]; ring]
  generalize 2 ^ K = P at *
  have cube : P ≤ P * P * P := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have table : 2 * (P * P) * (1 + (K + K) + 2) ≤ 6 * (P * P * P) :=
    (Nat.mul_le_mul_left _ (show _ ≤ 3 * P by omega)).trans_eq (by ring)
  have pieces : K * (X * (s + 3)) + K * (X * 3) ≤ 7 * (P * P * P * (X * s)) :=
    calc _ = K * (X * (s + 6)) := by ring
      _ ≤ P * P * P * (X * (7 * s)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have one := Nat.le_mul_of_pos_right (P * P * P) (Nat.mul_pos X_pos s_pos)
  have own : s ≤ P * P * P * (X * s) := (Nat.le_mul_of_pos_left _ X_pos).trans (Nat.le_mul_of_pos_left _ (by omega))
  omega

variable {M τ}

/-- The referee can combine σ with one piece of each lookup from team r and one from the first team r₀. The view grows
by the two digests and the extra bits of these pieces. -/
theorem IsLookup.combine [DecidableEq R] {free : Finset R} {r r₀ : R} {m s : ℕ} {σ : Quantity K f T}
    {z v : Fin K → M.Piece → Quantity K f T} (h : IsLookup τ (insert r free) m s σ) (s_pos : 0 < s) (used : r ∉ free)
    (used₀ : r₀ ∉ free) (hz : ∀ k, Served M τ r s σ k (z k)) (hv : ∀ k, Served M τ r₀ 0 (fun _ _ _ => 1) k (v k))
    (π : Fin K → M.Piece) (g : F2 × V K × V K → F2) :
    IsLookup τ free (m + 2 * (μ + K * a)) (roundSize K B f * s)
      fun S q y => g (σ S q y, fun k => z k (π k) S q y, fun k => v k (π k) S q y) := by
  obtain ⟨circuit, view, ignores, determines⟩ := h
  obtain ⟨pack, unpack, inverse⟩ := exists_packing (V m × (V μ × (Fin K → V a)) × V μ × (Fin K → V a))
    (m := m + 2 * (μ + K * a)) (by simp [Module.finrank_pi_fintype]; omega)
  let told (r : R) (y : Fin T → V f) : (Fin K → V f) →ₗ[F2] V μ × (Fin K → V a) :=
    (M.digest (τ.team r y)).prod (.pi fun k => M.extra (π k) (τ.team r y))
  refine ⟨fun q y => ?_, fun y => pack ∘ₗ (view y).prod ((told r y).prod (told r₀ y)), fun r' hr' y u => ?_,
    fun S y q q' same => ?_⟩
  · refine ((HasCirc.table g).comp ((circuit q y).prodMk ((HasCirc.pi_const fun k => (hz k).circuit (π k) q y).prodMk
      (HasCirc.pi_const fun k => (hv k).circuit (π k) q y)))).mono ?_
    simpa [roundSize] using size_le (K := K) (X := entries B f) (Nat.two_pow_pos _) s_pos
  · have keeps {r : R} (used : r ∉ free) : τ.team r (τ.replace r' y u) = τ.team r y :=
      funext (τ.replace_other (fun e : r = r' => used (e ▸ hr')) y u)
    simp only [told, ignores r' (mem_insert_of_mem hr'), keeps used, keeps used₀]
  · obtain ⟨old, same⟩ := Prod.mk.inj (LeftInverse.injective inverse same)
    obtain ⟨⟨digest, extra⟩, digest₀, extra₀⟩ := (Prod.mk.inj same).imp Prod.mk.inj Prod.mk.inj
    have known (u) := @determines S (τ.replace r y u) q q' (by rwa [ignores r (mem_insert_self ..)])
    exact congrArg g (Prod.ext (determines S y old) (Prod.ext
      (funext fun k => (hz k).determined _ S y q q' known digest (congrFun extra k))
      (funext fun k => (hv k).determined _ S y q q' (fun _ => rfl) digest₀ (congrFun extra₀ k))))

end LearningDnf.Identity
