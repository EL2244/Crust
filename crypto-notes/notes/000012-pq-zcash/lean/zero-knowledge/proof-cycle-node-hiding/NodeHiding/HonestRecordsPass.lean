import NodeHiding.AttemptFromRecord
import NodeHiding.TypedCheck
/-! Honest records pass VTyped. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F
attribute [local irreducible] tot dot hatK hatF ext oo ss ff W' GG sent runc gam prover colU
variable {P} {W : ℕ → ℕ → K} {x : Fin 8 → K}

theorem parts_get (v d : Vw K F) (n : ℕ) : (parts v n).length = n + 1 ∧ ∀ i ≤ n, (parts v n).reverse.getD i d = part i v := by
  induction n with
  | zero => exact ⟨rfl, fun i l => by obtain rfl := Nat.le_zero.mp l; rfl⟩
  | succ n ih =>
    refine ⟨by simp only [parts, List.length_cons, ih.1], fun i l => ?_⟩
    rw [parts, List.reverse_cons]
    rcases Nat.lt_or_eq_of_le l with l | rfl
    · rw [List.getD_append _ _ _ _ (by simpa [ih.1] using l), ih.2 i (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by simp [ih.1])]; simp [ih.1]

theorem asm_parts (v : Vw K F) : asm ((parts v 42).map some) = v := by
  have r : ∀ ms : List (Vw K F), (ms.map some).reduceOption = ms := fun ms => by induction ms <;> simp [*]
  have k : ∀ k, rnd k ≤ 42 := by decide +kernel
  have g := (parts_get v ⟨0, 0, 0, 0, 0, 0⟩ 42).2
  generalize parts v 42 = l at g
  simp only [asm, r, g _ (k _), g 33 (by norm_num), g 40 (by norm_num), g 41 (by norm_num), g 42 le_rfl, part, if_true]

theorem W1_bare (c : ℕ → Coin F) (f : Fin k0 → F) :
    dot (W1 S P c) (nat f) = dot (W1 S P.bare c) (nat f) + lam3 c * mpart S c f P.M := by
  have a : ∀ p, W1 S P c p = W1 S P.bare c p + (lam3 c * ∏ e ∈ range 8, ℓ c e) *
      ext 6 (ϑ c) (fun ν => gam S c fun s r => row (P.M s r) ν p) 0 := fun p => by
    have : (fun ν => row (WW S P c) ν p) = fun ν => (∏ e ∈ range 8, ℓ c e) * (gam S c fun s r => row (P.M s r) ν p)
        + row (WW S P.bare c) ν p := funext fun ν => by
      simp only [row, WW, Γ, Circ.bare, Pi.zero_apply, gam_zero]; ring
    simp only [W1, W', this, ext_lin]; ring
  rw [_root_.funext a, dot_comm, dot_lin, mpart, dot_comm, dot_comm (nat f), mul_assoc]

theorem mpart_sum (c : ℕ → Coin F) (f : Fin k0 → F) (s : Finset ℕ) (B : ℕ → ℕ → ℕ → ℕ → ℕ → F) (a : ℕ → F) :
    mpart S c f (fun t r u j => ∑ q ∈ s, B q t r u j * a q) = ∑ q ∈ s, mpart S c f (B q) * a q := by
  simp only [mpart, row, gam_sum S c s a, dot, ext_top, mul_sum, sum_mul]
  refine (sum_congr rfl fun p _ => sum_comm).trans (sum_comm.trans ?_)
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun ν _ => by ring

theorem typed_honest [Finite K] [Finite F] [CharP F 2] {Z : Type} {e : ℕ} (hZ : P.Z) (s : Sat S P x W) (h) (d) (π : Rc K F Z e)
    (hπ : π = prec (iop S P) h x W d) (g : InCut S π.2.2.1.2.tail) :
    VTyped S P.bare h x π (mpart S (feed π.2.2.1.2.tail) (asm π.2.2.1.1).f1 P.M) := by
  obtain ⟨κ, dg, ⟨ms, cs⟩, so⟩ := π
  simp only [prec, Prod.mk.injEq, iop_n, iop_leaf, iop_opened] at hπ
  obtain ⟨rfl, e1, e2, e3⟩ := hπ
  rw [← e1] at e2 e3
  rw [← e2] at e3
  obtain ⟨⟨l, ch⟩, fd⟩ := (run_eq_iff _ _ _ _).mp e2.symm
  clear e2
  obtain _ | ⟨a, cs⟩ := cs
  · simp at l
  simp only [List.tail_cons, List.length_cons, Nat.reduceEqDiff] at g l fd e3 ch
  rw [fed_cons, msgs_cut S _ _ g, msgs_eq S P _ _ cs fun _ _ => rfl, l] at fd
  have v : asm ms = view S P W (feed cs) d.1 := fd ▸ asm_parts _
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (g.1.2.2.2.2 l.ge)
  have q := eq1_view S (feed cs) d.1 (sat_put S hZ s _)
  have n : nn S P.bare (feed cs) = nn S P (feed cs) := by
    have : NN S P.bare (feed cs) = NN S P (feed cs) := by funext i j; simp only [NN, Circ.bare]
    funext i; simp only [nn, this]
  simp only [VTyped, List.tail_cons, v]
  refine ⟨ch, t, ht, ?_, eq2_view S _ _ (sat_put S hZ s _) ht, fun j => ⟨d.2.2 (t j), ?_, ?_⟩⟩
  · rw [← W1_bare, q]; simp only [runc, n]
  · rw [e3]; exact if_pos ⟨l, g, j, by rw [ht]; rfl⟩
  · rw [e1]; simp only [view, ht, Option.elim_some]
end NodeHiding
