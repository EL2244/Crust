import NashFromLpn.Boxes.CoPaths
import PathHiding.Trees.Keys

/-!
# Punctured keys (Section 6.1)

The circuit `G` stretches `N` bits by one, and `expand G Y` iterates it until it has filled an element of `Y`.

The reductions here and in the following files use the bookkeeping of the companion paper (note 000033). A budget `A` records the size of the
construction, and the size `S` and advantage `ε` for which its parts are secure. Then `μ ∼[A, e] ν` says that circuits of size
`S - C` tell `μ` from `ν` with advantage at most `C ε`, where `C` is the `e`-th power of the size of the construction. So a
statement that begins with `∃ e` has a polynomial loss. The tactic `small` bounds the sizes of the reductions, and Lean adds up
the exponents.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography PathHiding

variable {N : ℕ} (G : Generator N)

/-- The tree of keys of Goldreich, Goldwasser and Micali. The paper writes `k[p]` for `(tree G).walk k p`. -/
def tree : TreeProgram (Str N) (Str N) := ⟨expand G (F2 → Str N), id⟩

/-- The key `k` punctured at `p`, in a register with `D` places. -/
def puncture (D : ℕ) (k : Str N) (p : List F2) : Fin D → Str N := register D (Co (tree G) k p)

theorem puncture_ofFn {D : ℕ} (k : Str N) (z : Str D) : puncture G D k (List.ofFn z) = (tree G).coPath k z :=
  (coPath_eq_register ..).symm

/-- A string that is masked by the generator looks uniform. -/
theorem masked_alike : ∃ e, ∀ {A : Budget} {N : ℕ} {G : Generator N}, SecureGenerator A G →
    ∀ {Y : Type} [Bits Y] [AddCommGroup Y] [LinearBits Y] [Coded (Idx Y)] [Finite Y], len Y ≤ A.size →
      ∀ y : Y, (law fun k => y + expand G Y k) ∼[A, e] unif Y :=
  ⟨_, fun hG Y _ _ _ _ _ short y =>
    ((expand_alike.choose_spec hG Y (.of_le_base short)).map (y + ·) (by small)).congr rfl (law_add_left y).symm⟩

/-- If a pair looks uniform, then its second part looks uniform beside a copy of the first. -/
private theorem uniform_beside_register {Y : Type} [Bits Y] [Finite Y] [Nonempty Y] (out : Str N → Y) (D : ℕ) (p : List F2)
    (S : ℕ) (ε : ℝ) (h : (law fun k => ((tree G).coPath k p.get, out ((tree G).walk k (List.ofFn p.get)))) ≈[S + 0, ε] unif _) :
    (law fun k => (puncture G D k p, out ((tree G).walk k p))) ≈[S, (2 : ℕ) * ε] (law (puncture G D · p)).prod (unif Y) := by
  have copy (k : Str N) : puncture G D k p = register D (List.ofFn ((tree G).coPath k p.get)) := by
    rw [← Co_ofFn, List.ofFn_get, puncture]
  rw [← unif_prod_unif, List.ofFn_get] at h
  simp only [copy, Nat.cast_ofNat, two_mul]
  exact h.prod_map_fst.map_proj (((isProj_register []).comp IsProj.id.fst).prodMk IsProj.id.snd)

/-- **Lemma 6.2.** To the holder of a key punctured at `p`, what is generated from the key at `p` looks uniform. -/
theorem punctured_key : ∃ e, ∀ {A : Budget} {N : ℕ} {G : Generator N}, SecureGenerator A G →
    ∀ {Y : Type} [Bits Y] [AddCommGroup Y] [LinearBits Y] [Coded (Idx Y)] [Finite Y], len Y ≤ A.size →
      ∀ (D : ℕ) (p : List F2), p.length ≤ A.size → ∀ (Δ : Str N) (y : Y),
        (law fun k => (puncture G D k p, y + expand G Y ((tree G).walk k p + Δ))) ∼[A, e]
          (law (puncture G D · p)).prod (unif Y) :=
  ⟨_, fun {A N G} hG Y _ _ _ _ _ short D p shallow Δ y =>
    have generates : (TreeProgram.mk (expand G (F2 → Str N)) fun k => y + expand G Y (k + Δ)).Generates A _ _ :=
      .intro (by small) (by small) (expand_alike.choose_spec hG (F2 → Str N) (by small))
        ((masked_alike.choose_spec hG short y).congr (law_comp (law_add_right Δ) fun k => y + expand G Y k) rfl)
    (punctured_alike.choose_spec generates (.of_le_base shallow) p.get).reduce
      (uniform_beside_register G (fun k => y + expand G Y (k + Δ)) D p) (by small)⟩

end NashFromLpn
