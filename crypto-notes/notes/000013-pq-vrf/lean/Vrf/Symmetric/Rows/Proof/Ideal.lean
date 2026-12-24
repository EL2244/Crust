import Vrf.Symmetric.Rows.Statement.Ideal
import Vrf.Symmetric.Rows.Proof.Short
import Vrf.Symmetric.Rows.Proof.Rows
/-! # The bridges for the AES-mode VRF and Ascon's 128-bit form -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Function Fintype
open Common hiding right beside
open Common.Prog
variable {G Z : Type} {RG : G → Type} {V : Z → Type}
theorem Row.beside_exact {m : ℕ} {R : Row RG m} {K : Type} [Field K] [Algebra F2 K] {C : Circuit K R.St m} {d} (h : R.Exact C d) : (R.beside V).Exact C d :=
  ⟨h.graded, h.honest, h.forces⟩
theorem Row.beside_opens {m : ℕ} {R : Row RG m} (h : R.Opens) : (R.beside V).Opens := fun g y hy => by
  rw [Math.fixed_left] at hy; rw [val_left]; exact h _ y hy
theorem beside_listing {O : Type} (C : Keyed G RG O) (g : (z : Z) → V z) (E : Env G RG) (B) :
    (beneath C V).listing (beside E (.fixed g)) B = C.listing E fun pk => computed g (B pk) := by
  rw [listing_via _ (via_filled E g) (beneath C V) (kg := C.keygen) (v := C.value) (left_filled ..) fun _ _ _ => left_filled ..]
  simp only [computed_eq]
theorem bridge {k d r} {R : Direct RG (8 * k)} {C : Circuits R} (m : Meets k R C d) (ρ g y₀ game I ε) (a : ∃ a, Law.Calls (fun _ => true) R.keygen a)
    (rd : ∀ pk, Law.Calls (fun _ => true) (R.read pk) r) (pt : ∀ pk x, Law.Calls (fun _ => true) (R.point pk x) 1)
    (real : ∀ X, game (beside (.random ρ) (.fixed g)) X = (R.keyed R.offset).listing (.random ρ) fun pk => computed g (X pk))
    (ideal : ∀ X p h n j l, (∀ pk, Law.Calls (onOracle Sum.isRight) (X pk) p) → Budget X Sum.isLeft h n j l → ε p h n j l (game I X)) :
    Bridge (V := V) R C d ρ g y₀ r game I ε := by
  intro Γ β c b z s hp hc A u n l h w p hA a₁ a₂ L N X
  let R' := R.beside V; let E : Env _ (Two RG V) := beside (.random ρ) (.fixed g)
  obtain ⟨a, ha⟩ := a
  have b₁ := (budgets _ _ _ R' Sum.isLeft r 1 y₀ u n l h w ⟨⟨a, calls_left ha⟩, fun _ => calls_left (rd _), fun _ _ => calls_left (pt ..)⟩).1 _ _ _ _ _ _ A hA a₁
  have b₂ := (budgets _ _ _ R' Sum.isRight 0 0 y₀ u n l h p ⟨⟨0, calls_left_right _⟩, fun _ => calls_left_right _, fun _ _ => calls_left_right _⟩).1
    _ _ _ _ _ _ A hA a₂
  refine ⟨?_, ideal X _ _ _ _ _ (fun pk => Law.calls_mono (b₂.calls pk) (by omega))
    ⟨fun pk => Law.calls_mono (b₁.calls pk) (by omega), b₁.ask, b₁.guess, b₁.list⟩⟩
  have := leanSecret _ _ _ R' Γ _ d c b z E (Row.beside_exact (m.exact _ β)) (Row.beside_opens m.opens) hp
    (Proof.whole_beside (Proof.whole_random _) (Proof.whole_fixed _)) s y₀ A u n hA hc
  have y : R'.zero E ≤ 1 / 2 ^ 128 := by
    rw [Direct.zero, pr_left]
    exact (steady_of_tabled (Proof.whole_tabled (Proof.whole_random ρ) _)).one fun g => by
      rw [Math.fixed_pr]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (m.zero g)
  refine this.trans (add_le_add_left (add_le_add_left (add_le_add (le_of_eq ?_) y) _) _)
  rw [real, ← beside_listing]
  exact congrArg (fun v => (carry (beneath (R.keyed R.offset) V) (left R.keygen) v).listing E X) (funext₃ fun _ _ _ => (via_map ..).symm)
theorem random_pure (g : (z : Z) → V z) : Via (.fixed g) (.random fun z => .pure (g z)) call := .of_law fun α p => by
  rw [Env.law_fixed, Env.law_random]
  generalize e : (fun _ => none : (z : Z) → Option (V z)) = T
  have i : ∀ z v, T z = some v → v = g z := e ▸ nofun
  clear e
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext fun b => ih b T i)
  | ask x k ih =>
    cases h : T x <;> simp only [fixed, lazy, h, PMF.pure_bind]
    · refine ih _ _ fun z v e => ?_
      by_cases c : z = x
      · subst c; rw [update_self] at e; exact (Option.some.inj e).symm
      · exact i z v (update_of_ne c _ T ▸ e)
    · rw [i x _ h]; exact ih _ T i
theorem withFixed_law (ρ : (x : G) → PMF (RG x)) (g : (z : Z) → V z) {α} (p : Prog _ (Two RG V) α) :
    (Env.random (withFixed ρ g)).law p = (beside (.random ρ) (.fixed g)).law p := by
  rw [((random_pure g).onRight' (.random ρ)).congr (k := call) fun | .inl _ | .inr _ => rfl, via_self,
    Via.randomTwo ρ (fun z => .pure (g z)) (μ := withFixed ρ g) (fun _ => rfl) (fun _ => rfl), via_self]
theorem aesBridge {k d r} {R : Direct RG (8 * k)} {C : Circuits R} (m : Meets k R C d) [∀ x, Fintype (RG x)] [∀ z, Fintype (V z)] (ρ g y₀ game I ε)
    (a : ∃ a, Law.Calls (fun _ => true) R.keygen a)
    (rd : ∀ pk, Law.Calls (fun _ => true) (R.read pk) r) (pt : ∀ pk x, Law.Calls (fun _ => true) (R.point pk x) 1)
    (real : ∀ X, game (beside (.random ρ) (.fixed g)) X = (R.keyed R.offset).listing (.random ρ) fun pk => computed g (X pk))
    (ideal : ∀ X p h n j l, (∀ pk, Law.Calls (onOracle Sum.isRight) (X pk) p) → Budget X Sum.isLeft h n j l → ε p h n j l (game I X)) :
    AesBridge (V := V) R C d ρ g y₀ r game I ε := by
  intro u ν P ok ex hν fi fl A q n l h w p hA a₁ a₂ X
  let R' := R.beside V
  obtain ⟨a, ha⟩ := a
  have b₁ := (budgets _ _ _ R' Sum.isLeft r 1 y₀ q n l h w ⟨⟨a, calls_left ha⟩, fun _ => calls_left (rd _), fun _ _ => calls_left (pt ..)⟩).2 _ _ _ ν A hA a₁
  have b₂ := (budgets _ _ _ R' Sum.isRight 0 0 y₀ q n l h p ⟨⟨0, calls_left_right _⟩, fun _ => calls_left_right _, fun _ _ => calls_left_right _⟩).2
    _ _ _ ν A hA a₂
  refine ⟨?_, ideal X _ _ _ _ _ (fun pk => Law.calls_mono (b₂.calls pk) (by omega))
    ⟨fun pk => Law.calls_mono (b₁.calls pk) (by omega), b₁.ask, b₁.guess, b₁.list⟩⟩
  have : ∀ x, Fintype (Two RG V x) := fun x => by cases x <;> infer_instance
  have := m.finite.1
  refine (aesSecret _ _ _ R' u _ d (withFixed ρ g) (Row.beside_exact (m.exact _ _)) (Row.beside_opens m.opens) ok ex ν y₀ A q n hν
    (Finite.of_injective (fun s : R.St => (s.x, s.pk, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)) m.value fl hA).trans (add_le_add_left (le_of_eq ?_) _)
  rw [real, ← beside_listing, Keyed.listing, System.chance, Env.Pr, withFixed_law]
  exact congrArg (fun v => (carry (beneath (R.keyed R.offset) V) (left R.keygen) v).listing (beside (.random ρ) (.fixed g)) X)
    (funext₃ fun _ _ _ => (via_map ..).symm)
theorem modeBridge : ModeBridge := fun In => by
  refine ⟨bridge mode_meets _ _ _ _ _ _ ?a ?b ?c ?d ?e, aesBridge mode_meets _ _ _ _ _ _ ?a ?b ?c ?d ?e⟩
  exacts [⟨2, fun _ _ _ _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun X => (modeListing In X).1 _,
    fun X p h n j l a b q => (modeListing In X).2 p h n j l q a ⟨b.calls, b.ask, b.guess, b.list⟩]
theorem shortBridge : ShortBridge := fun In => by
  refine ⟨bridge short_meets _ _ _ _ _ _ ?a ?b ?c ?d ?e, aesBridge short_meets _ _ _ _ _ _ ?a ?b ?c ?d ?e⟩
  exacts [⟨1, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩,
    fun X => (shortListing In X).1 _, fun X p h n j l a b => (shortListing In X).2 p h n j l a ⟨b.calls, b.ask, b.guess, b.list⟩]
theorem sumAesSecret : SumAesSecret := by
  intro In x u ν R C P ok ex hν fi fl B q v h n l Q hA hB hn hq hh hl
  have bd := (budgets _ _ _ R Sum.isRight 0 1 (0 : Blk) q n l h v
    ⟨⟨0, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩).2 u C 15 ν B hA hB
  have := (sum_meets (In := In)).finite.1
  exact (aesSecret _ _ _ R u C 15 (sumLaw In) (sum_meets.exact _ u.toK) sum_meets.opens ok ex ν (0 : Blk) B q n hν
    (Finite.of_injective (fun s : R.St => (s.x, s.pk, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)) sum_meets.value fl hA).trans
    (add_le_add_left (sumListing In x _ _ _ _ _ Q bd hn (by omega) hh hl).1 _)
end Vrf.Symmetric.Rows
