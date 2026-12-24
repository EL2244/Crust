import LpnObfuscation.Lpn.LooksUniform

/-! # Low rank plus noise (Definition 9.1) -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Finset

variable {G : GateSet} {n k k' S S' : ℕ} {p p' ε ε' : ℝ}

/-- Any `k` entries of one column of `N` are all 1 with probability at most `p ^ k`. -/
def ErrorsAreRare (N : Law (Table n)) (p : ℝ) : Prop :=
  ∀ ξ (Y : Finset (Row n)), (N.pr fun N => ∀ r ∈ Y, N r ξ = 1) ≤ p ^ #Y

/-- There is a random pair `(F, N)` in which `F` has rank at most `k`, the errors `N` have rate at most `p`, and `F + N`
is pseudorandom. -/
def HasPair (G : GateSet) (n k : ℕ) (p : ℝ) (S : ℕ) (ε : ℝ) : Prop :=
  ∃ π : Law (Table n × Table n), (∀ x ∈ π.support, x.1.rank ≤ k) ∧ ErrorsAreRare (π.map Prod.snd) p ∧
    (π.map fun x => x.1 + x.2) ≈[G; S, ε] unif _

theorem HasPair.mono (h : HasPair G n k p S ε) (hk : k ≤ k') (nonneg : 0 ≤ p) (hp : p ≤ p') (hε : ε ≤ ε') :
    HasPair G n k' p' S ε' :=
  let ⟨π, rank, rare, hidden⟩ := h
  ⟨π, fun x hx => (rank x hx).trans hk, fun ξ Y => (rare ξ Y).trans (pow_le_pow_left₀ nonneg hp _), hidden.mono le_rfl hε⟩

/-! ## Matrices with independent entries -/

/-- The entry at `(r, ξ)` is drawn from `K r ξ`. -/
def entrywise (K : Row n → Str n → Law F2) : Law (Table n) := Law.pi fun r => Law.pi fun ξ => K r ξ

theorem unif_table : unif (Table n) = entrywise fun _ _ => unif F2 := by
  rw [entrywise, ← unif_pi, ← unif_pi]; rfl

theorem entrywise_bind (K : Row n → Str n → Law F2) (K' : Row n → Str n → F2 → Law F2) :
    ((entrywise K).bind fun V => entrywise fun r ξ => K' r ξ (V r ξ)) = entrywise fun r ξ => (K r ξ).bind (K' r ξ) := by
  simp only [entrywise, Law.pi_bind]; rfl

theorem entrywise_map (K : Row n → Str n → Law F2) (f : Row n → Str n → F2 → F2) :
    ((entrywise K).map fun V => Matrix.of fun r ξ => f r ξ (V r ξ)) = entrywise fun r ξ => (K r ξ).map (f r ξ) := by
  simp only [entrywise, Law.pi_map]; rfl

/-- Redrawing each entry, from a law that depends on that entry alone, costs a reduction nothing. -/
theorem indist_entrywise {μ ν : Law (Table n)} (h : μ ≈[G; S, ε] ν) (K : Row n → Str n → F2 → Law F2) :
    (μ.bind fun V => entrywise fun r ξ => K r ξ (V r ξ)) ≈[G; S, ε]
      ν.bind fun V => entrywise fun r ξ => K r ξ (V r ξ) := by
  -- Draw the new entries for both values of each old one in advance.
  let tables := Law.pi fun r => Law.pi fun ξ => Law.pi (K r ξ)
  have look (V : Table n) : (entrywise fun r ξ => K r ξ (V r ξ)) = tables.map fun t r ξ => t r ξ (V r ξ) := by
    have one (r ξ) : K r ξ (V r ξ) = (Law.pi (K r ξ)).map (· (V r ξ)) := (Law.pi_map_apply ..).symm
    simp only [entrywise, one, Law.pi_map]; rfl
  have swap (μ : Law (Table n)) : (μ.bind fun V => entrywise fun r ξ => K r ξ (V r ξ)) =
      tables.bind fun t => μ.map fun V r ξ => t r ξ (V r ξ) := (Law.bind_congr _ look).trans (Law.bind_comm ..)
  rw [swap, swap]
  exact IndistWith.bind _ fun t => h.map_shift (β := Row n → Str n → F2) <|
    .pi fun r => .pi fun ξ => (IsShift.of_F2 (t r ξ)).comp ((IsShift.apply ξ).comp (IsShift.apply r))

/-- Suppose that, given `ω`, a pseudorandom matrix has independent entries that rarely differ from those of a matrix
`F ω` of low rank. The differences are then the errors of a pair. -/
theorem HasPair.intro {Ω : Type} (ρ : Law Ω) (F : Ω → Table n) (K : Ω → Row n → Str n → Law F2)
    (rank : ∀ ω ∈ ρ.support, (F ω).rank ≤ k)
    (rare : ∀ ξ (Y : Finset (Row n)), (ρ.ex fun ω => ∏ r ∈ Y, (K ω r ξ).pr (· ≠ F ω r ξ)) ≤ p ^ #Y)
    (hidden : (ρ.bind fun ω => entrywise (K ω)) ≈[G; S, ε] unif _) : HasPair G n k p S ε := by
  refine ⟨ρ.bind fun ω => (entrywise (K ω)).map fun B => (F ω, B - F ω), fun x hx => ?_, fun ξ Y => ?_, ?_⟩
  · obtain ⟨ω, hω, hx⟩ := Law.mem_support_bind.1 hx
    obtain ⟨B, -, rfl⟩ := Law.mem_support_map.1 hx
    exact rank ω hω
  · refine le_of_eq_of_le (Law.ex_congr ρ fun ω => ?_) (rare ξ Y)
    calc ((entrywise (K ω)).pr fun B => ∀ r ∈ Y, B r ξ - F ω r ξ = 1)
        = (entrywise (K ω)).pr fun B => ∀ r ∈ Y, B r ξ ≠ F ω r ξ := by
          simp only [(by decide : ∀ a b : F2, a - b = 1 ↔ a ≠ b)]
      _ = ∏ r ∈ Y, (Law.pi (K ω r)).pr (· ξ ≠ F ω r ξ) := Law.pr_pi_forall_mem _ Y fun r (row : Str n → F2) => row ξ ≠ F ω r ξ
      _ = _ := prod_congr rfl fun r _ => Law.pr_pi_apply (K ω r) ξ (· ≠ F ω r ξ)
  · simpa only [Law.bind_map, Law.map_map, add_sub_cancel, Law.map_id] using hidden

end LpnObfuscation
