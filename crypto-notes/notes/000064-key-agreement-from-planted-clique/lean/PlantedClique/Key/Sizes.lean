import PlantedClique.Parameters.Crude
import PlantedClique.Machines.Reals
import PlantedClique.Patterns

/-!
# Parameters and patterns as inputs of a machine

A machine receives the parameters as the three numbers `v`, `b` and `m`, in unary. So polynomial time means time
`m ^ O(1)`, with an exponent that does not depend on the pattern. In that time the machine can compute the numbers that
a run uses, and list all patterns on the nodes 0, ..., v. It can also list all parameters with `m` up to a given bound.

The notation for polynomial time is explained in `Machines.lean`.
-/

noncomputable section

namespace PlantedClique

open Complexity Finset

variable {α : Type} {e : α → Tree}

namespace Params

instance : Coded Params := .comap (fun L => (L.v, L.b, L.m)) fun _ _ same => by ext <;> simp_all

variable {L : α → Params}

/-- If `m` is polynomial, then a power that is at most `m` can be written out in unary. -/
private theorem ptime_pow (hm : PBound e fun a => (L a).m) {x y z : α → ℕ} (eq : ∀ a, z a = x a ^ y a)
    (small : ∀ a, z a ≤ (L a).m) (hx : PTime e x := by ptime) (hy : PTime e y := by ptime) : PTime e z :=
  (hx.powNat hy (hm.of_le fun a => eq a ▸ small a)).congr eq

/-! ## The numbers of Table 1 -/

section

variable (hL : PTime e L)

include hL

@[ptime] theorem ptime_v : PTime e fun a => (L a).v := PTree.fst hL

@[ptime] theorem ptime_b : PTime e fun a => (L a).b := (PTree.snd hL).fst

@[ptime] theorem ptime_m : PTime e fun a => (L a).m := (PTree.snd hL).snd

@[ptime] theorem ptime_p : PTime e fun a => (L a).p := by unfold p; ptime

@[ptime] theorem ptime_R : PTime e fun a => (L a).R := by simp only [R_def]; ptime

@[ptime] theorem ptime_ℓ : PTime e fun a => (L a).ℓ :=
  ptime_pow (ptime_m hL).pbound (fun a => ℓ.eq_1 (L a)) fun a => (L a).ℓ_le_m

@[ptime] theorem ptime_n : PTime e fun a => (L a).n :=
  ptime_pow (ptime_m hL).pbound (fun a => n.eq_1 (L a)) fun a => (L a).n_le_m

@[ptime] theorem ptime_s : PTime e fun a => (L a).s :=
  have power (L : Params) : L.s = 2 ^ ((L.ℓ / 2 - 2 * L.b) * L.p) := by rw [s, s₀, pow_mul]
  ptime_pow (ptime_m hL).pbound (fun a => power (L a)) fun a => (L a).s_le_m

@[ptime] theorem ptime_ν : PTime e fun a => (L a).ν := by unfold ν; ptime

@[ptime] theorem ptime_K : PTime e fun a => (L a).K := by unfold K; exact (ptime_m hL).powConst _

@[ptime] theorem ptime_K' : PTime e fun a => (L a).K' := by unfold K'; exact (ptime_m hL).powConst _

@[ptime] theorem realTime_ρ : RealTime e fun a => (L a).ρ := by unfold ρ; polytime

/-- The dimensions of all the rounds are at most `m²`, so they too can be written out in unary. -/
theorem ptime_dim (t : α → ℕ) (le : ∀ a, t a ≤ (L a).R + 1) (ht : PTime e t := by ptime) :
    PTime e fun a => (L a).n ^ t a :=
  (ptime_n hL).powNat ht (((ptime_m hL).pbound.pow 2).of_le fun a => (L a).n_pow_le (le a))

end

/-! ## Listing the parameters -/

/-- From `v` and `b` a machine can write down the parameters, if `m` is polynomial. -/
theorem ptime_of_pbound (hv : PTime e fun a => (L a).v) (hb : PTime e fun a => (L a).b)
    (hm : PBound e fun a => (L a).m) : PTime e L := by
  have hℓ : PTime e fun a => (L a).ℓ := ptime_pow hm (fun a => ℓ.eq_1 (L a)) (fun a => (L a).ℓ_le_m) (.const 2) hb
  have hn : PTime e fun a => (L a).n := ptime_pow hm (fun a => n.eq_1 (L a)) (fun a => (L a).n_le_m) (.const 2) hℓ
  exact hv.pair (hb.pair (ptime_pow hm (fun a => m.eq_1 (L a)) (fun _ => le_rfl) hn (by unfold p; ptime)))

private theorem v_lt_m (L : Params) : L.v < L.m := L.v_lt_p.trans_le (L.p_le_ℓ.trans L.ℓ_le_m)

private theorem b_lt_m (L : Params) : L.b < L.m := (ℓ.eq_1 L ▸ Nat.lt_two_pow_self).trans_le L.ℓ_le_m

/-- The parameters with `m ≤ N`. -/
abbrev UpTo (N : ℕ) : Type := {L : Params // L.m ≤ N}

instance (N : ℕ) : Fintype (UpTo N) :=
  .ofInjective (β := Fin N × Fin N) (fun ⟨L, le⟩ => (⟨L.v, L.v_lt_m.trans_le le⟩, ⟨L.b, L.b_lt_m.trans_le le⟩))
    fun ⟨_, _⟩ ⟨_, _⟩ same => by ext <;> simp_all

/-- To list them, a machine tries all `v` and `b` below `N`. It compares the logarithms of `m` and `N`, since `m` itself
may be too large to compute. -/
theorem listed {N : α → ℕ} (hN : PTime e N) : Listed e fun a => UpTo (N a) := by
  let Passes (N v b : ℕ) := 1 ≤ v ∧ (100 * (v + 1) ^ 2) ^ 4 ≤ 2 ^ b ∧ 2 ^ b * (100 * (v + 1) ^ 2) ≤ Nat.log 2 N
  have logarithms (L : Params) {N : ℕ} (pos : 0 < N) : L.m ≤ N ↔ 2 ^ L.b * (100 * (L.v + 1) ^ 2) ≤ Nat.log 2 N := by
    rw [m, n, ℓ, p, ← pow_mul, Nat.le_log_iff_pow_le one_lt_two pos.ne']
  -- A pair that passes gives parameters, which the machine can write down.
  let Choice (N : ℕ) := {c : Fin N × Fin N // Passes N c.1 c.2}
  let found {N : ℕ} : Choice N → UpTo N
    | ⟨(v, b), passes⟩ => ⟨⟨v, b, passes.1, passes.2.1⟩, (logarithms _ v.pos).2 passes.2.2⟩
  have written : PTime (ext e fun a => Choice (N a)) fun p => (found p.2).val :=
    ptime_of_pbound PTree.self.snd.fst PTree.self.snd.snd (hN.weaken.pbound.of_le fun p => (found p.2).property)
  -- All parameters with `m ≤ N` are found in this way.
  refine .of_surjective (f := fun _ => found) (by polytime) written fun a ⟨L, le⟩ => ?_
  have passes : Passes (N a) L.v L.b := ⟨L.nodes, L.admissible, (logarithms L (L.m_pos.trans_le le)).1 le⟩
  exact ⟨⟨(⟨L.v, L.v_lt_m.trans_le le⟩, ⟨L.b, L.b_lt_m.trans_le le⟩), passes⟩, rfl⟩

end Params

/-! ## Patterns -/

namespace Pattern

instance {v : ℕ} : Coded (Pattern v) := .comap edges edges_injective

instance {v : ℕ} : Fintype (Pattern v) := .ofInjective edges edges_injective

@[ptime] theorem ptime_edges {v : α → ℕ} {H : ∀ a, Pattern (v a)} (hH : PTime e H) : PTime e fun a => (H a).edges := hH

/-- There are at most `m` sets of pairs of nodes. So a machine can go through them all, and list the patterns. -/
theorem listed {L : α → Params} (hL : PTime e L) : Listed e fun a => Pattern (L a).v := by
  let Pairs (L : Params) := Finset (Fin (L.v + 1) × Fin (L.v + 1))
  have few (L : Params) : 2 ^ (L.v + 1) ^ 2 ≤ L.m :=
    calc _ ≤ 2 ^ L.ℓ := Nat.pow_le_pow_right two_pos (le_trans (by rw [Params.p]; omega) L.p_le_ℓ)
      _ ≤ L.m := Params.n.eq_1 L ▸ L.n_le_m
  have sets : Listed e fun a => Pairs (L a) :=
    .finset (by ptime) ((Params.ptime_m hL).pbound.of_le fun a => by simpa [sq] using few (L a))
  -- A set that passes two tests is already the code of a pattern.
  let Passed (a : α) := {G : Pairs (L a) // (∀ e ∈ G, e.1 < e.2) ∧ ∀ u ≠ 0, (0, u) ∈ G}
  have given : PTime (ext e Passed) fun p => p.2.val := PTree.self.snd
  have written : PTime (ext e Passed) fun p => (ofEdges p.2.val).edges :=
    given.congr fun ⟨_, _, increasing, star⟩ => edges_ofEdges increasing star
  exact .of_surjective (ι := Passed) (f := fun _ G => ofEdges G.val) (.subtype sets (by polytime)) written
    fun _ H => ⟨⟨H.edges, H.increasing, H.star⟩, H.ofEdges_edges⟩

end Pattern

end PlantedClique
