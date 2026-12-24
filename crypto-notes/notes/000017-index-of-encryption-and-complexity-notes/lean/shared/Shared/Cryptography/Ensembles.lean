import Shared.Cryptography.Asymptotics
import Shared.Cryptography.Indist

/-! # Hybrid arguments for ensembles

The rules hold at the polynomial and at the subexponential level, and hide all sizes and losses. -/

noncomputable section
namespace Cryptography
open Complexity Filter Shared

variable {X Y Z A : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Bits (Y n)] [∀ n, Bits (Z n)]

/-- The maps `f n` have circuits of polynomial size. -/
def PolySize (f : ∀ n, X n → Y n) : Prop := ∃ s, PolyBounded s ∧ ∀ n, HasCirc (f n) (s n)

theorem PolySize.of_isProj {f : ∀ n, X n → Y n} (h : ∀ n, IsProj (f n)) : PolySize f :=
  ⟨_, .const 0, fun n => (h n).hasCirc⟩

theorem PolySize.comp {g : ∀ n, Y n → Z n} {f : ∀ n, X n → Y n} : PolySize g → PolySize f → PolySize fun n x => g n (f n x)
  | ⟨_, hs, hg⟩, ⟨_, ht, hf⟩ => ⟨_, hs.add ht, fun n => (hg n).comp (hf n)⟩

theorem PolySize.prodMk {f : ∀ n, X n → Y n} {g : ∀ n, X n → Z n} :
    PolySize f → PolySize g → PolySize fun n x => (f n x, g n x)
  | ⟨_, hs, hf⟩, ⟨_, ht, hg⟩ => ⟨_, hs.add ht, fun n => (hf n).prodMk (hg n)⟩

theorem monotonic_indist (μ ν : ∀ n, Law (X n)) : Monotonic fun n S ε => μ n ≈[S, ε] ν n := fun _ _ _ _ _ => Indist.mono

namespace Indistinguishable
variable {L : Level} [L.IsStandard] {μ ν π : ∀ n, Law (X n)} {μ' ν' : ∀ n, Law (Y n)} {t m : ℕ → ℕ}

/-- A reduction at each length, which adds `t n` gates and loses a factor `m n`. -/
theorem reduce (h : Indistinguishable μ ν L) (ht : PolyBounded t) (hm : PolyBounded m)
    (r : ∀ᶠ n in atTop, ∀ S ε, μ n ≈[S + t n, ε] ν n → μ' n ≈[S, m n * ε] ν' n) : Indistinguishable μ' ν' L :=
  Level.of_reduces (L := L) h (.linear (monotonic_indist μ ν) (monotonic_indist μ' ν') (.const 1) ht hm
    (r.mono fun _ r S ε _ h => r S ε (by simpa using h)))

theorem imp (h : Indistinguishable μ ν L) (r : ∀ᶠ n in atTop, ∀ S ε, μ n ≈[S, ε] ν n → μ' n ≈[S, ε] ν' n) :
    Indistinguishable μ' ν' L := Level.imp (L := L) h (monotonic_indist μ ν) r

theorem of_close {δ : ℕ → ℝ} (small : L fun n _ ε => δ n ≤ ε) (h : ∀ᶠ n in atTop, Close (δ n) (μ n) (ν n)) :
    Indistinguishable μ ν L :=
  Level.imp (L := L) small (monotonic_le δ) (h.mono fun _ h _ _ le => (h.mono le).indist)

theorem of_eventuallyEq (h : ∀ᶠ n in atTop, μ n = ν n) : Indistinguishable μ ν L :=
  of_close (δ := fun _ => 0) (Level.of_le_inv_two_pow (.of_forall fun _ => by positivity))
    (h.mono fun _ h => h ▸ Close.refl _)

theorem of_eq (h : ∀ n, μ n = ν n) : Indistinguishable μ ν L := of_eventuallyEq (.of_forall h)

theorem refl (μ : ∀ n, Law (X n)) : Indistinguishable μ μ L := of_eq fun _ => rfl

theorem symm (h : Indistinguishable μ ν L) : Indistinguishable ν μ L := h.imp (.of_forall fun _ _ _ => Indist.symm)

theorem trans (h : Indistinguishable μ ν L) (h' : Indistinguishable ν π L) : Indistinguishable μ π L :=
  Level.of_reduces (Level.and (L := L) h h' (monotonic_indist μ ν) (monotonic_indist ν π))
    (.linear ((monotonic_indist μ ν).and (monotonic_indist ν π)) (monotonic_indist μ π) (.const 1) (.const 0) (.const 2)
      (.of_forall fun _ _ _ _ h => (h.1.trans h.2).mono (by omega) (by push_cast; linarith)))

theorem polynomially (h : Indistinguishable μ ν L) : Indistinguishable μ ν :=
  Level.polynomially (L := L) h (monotonic_indist μ ν)

/-- A change of the security parameter. -/
theorem comp (h : Indistinguishable μ ν L) (k : ℕ → ℕ) {c : ℕ} (large : ∀ᶠ n in atTop, n ≤ k n ^ c) :
    Indistinguishable (fun n => μ (k n)) (fun n => ν (k n)) L := Level.comp (L := L) h (monotonic_indist μ ν) large

/-- Post-processing by circuits of polynomial size. -/
theorem map (h : Indistinguishable μ ν L) {f : ∀ n, X n → Y n} (hf : PolySize f) :
    Indistinguishable (fun n => (μ n).map (f n)) (fun n => (ν n).map (f n)) L :=
  let ⟨_, hs, circ⟩ := hf
  h.reduce hs (.const 1) (.of_forall fun n _ _ h => by simpa using h.map (circ n) le_rfl)

/-- What holds for every sequence of admissible choices holds for all such choices at once. -/
theorem forall_of_seq [∀ n, Nonempty (A n)] {f g : ∀ n, A n → Law (X n)}
    (h : ∀ a : ∀ n, A n, Indistinguishable (fun n => f n (a n)) (fun n => g n (a n)) L) :
    L fun n S ε => ∀ a, f n a ≈[S, ε] g n a :=
  Level.forall_of_seq (P := fun n a S ε => f n a ≈[S, ε] g n a) h fun _ => monotonic_indist _ _

/-- Whatever both experiments draw first may be fixed as advice. It need not be efficiently samplable. -/
theorem bind (ρ : ∀ n, Law (A n)) {f g : ∀ n, A n → Law (X n)}
    (h : ∀ a : ∀ n, A n, (∀ n, a n ∈ (ρ n).support) → Indistinguishable (fun n => f n (a n)) (fun n => g n (a n)) L) :
    Indistinguishable (fun n => (ρ n).bind (f n)) (fun n => (ρ n).bind (g n)) L := by
  have (n : ℕ) : Nonempty (ρ n).support := let ⟨a, ha⟩ := (ρ n).support_nonempty; ⟨⟨a, ha⟩⟩
  have all := forall_of_seq (A := fun n => (ρ n).support) (f := fun n a => f n a) (g := fun n a => g n a)
    fun a => h (fun n => a n) fun n => (a n).2
  refine Level.imp (L := L) all (fun _ _ _ _ _ h hS hε a => (h a).mono hS hε) (.of_forall fun n S ε h D hD => ?_)
  exact ((ρ n).abs_ex_sub_le fun _ => le_rfl).trans ((ρ n).ex_le_const_support fun a ha => h ⟨a, ha⟩ D hD)

/-- Randomized post-processing. -/
theorem bind_map (h : Indistinguishable μ ν L) (ρ : ∀ n, Law (A n)) {f : ∀ n, X n → A n → Y n}
    (hf : ∀ a : ∀ n, A n, PolySize fun n x => f n x (a n)) :
    Indistinguishable (fun n => (μ n).bind fun x => (ρ n).map (f n x)) (fun n => (ν n).bind fun x => (ρ n).map (f n x)) L :=
  (of_eq fun n => (μ n).bind_comm (ρ n) _).trans
    ((bind ρ (f := fun n a => (μ n).map (f n · a)) (g := fun n a => (ν n).map (f n · a)) fun a _ => h.map (hf a)).trans
      (of_eq fun n => (ρ n).bind_comm (ν n) _))

/-- **The hybrid argument,** with polynomially many steps. -/
theorem chain {H : ∀ n, ℕ → Law (X n)} (hm : PolyBounded m)
    (step : L fun n S ε => ∀ i < m n, H n i ≈[S, ε] H n (i + 1)) :
    Indistinguishable (fun n => H n 0) (fun n => H n (m n)) L :=
  Level.of_reduces step (.linear (fun _ _ _ _ _ h hS hε i hi => (h i hi).mono hS hε) (monotonic_indist _ _) (.const 1)
    (.const 0) hm (.of_forall fun n S _ _ h => (Indist.chain (H := H n) h).mono (by omega) le_rfl))

/-- The hybrid argument, with one step considered at each length. -/
theorem hybrid {H : ∀ n, ℕ → Law (X n)} (hm : PolyBounded m) (pos : ∀ᶠ n in atTop, 0 < m n)
    (step : ∀ i : ℕ → ℕ, (∀ᶠ n in atTop, i n < m n) → Indistinguishable (fun n => H n (i n)) (fun n => H n (i n + 1)) L) :
    Indistinguishable (fun n => H n 0) (fun n => H n (m n)) L := by
  have all := forall_of_seq (A := fun _ => ℕ) (f := fun n i => H n (i % m n)) (g := fun n i => H n (i % m n + 1))
    fun i => step _ (pos.mono fun n => Nat.mod_lt (i n))
  exact chain hm (Level.imp all (fun _ _ _ _ _ h hS hε a => (h a).mono hS hε)
    (.of_forall fun n S ε h i hi => by simpa [Nat.mod_eq_of_lt hi] using h i))

theorem prod (h : Indistinguishable μ ν L) (h' : Indistinguishable μ' ν' L) :
    Indistinguishable (fun n => (μ n).prod (μ' n)) (fun n => (ν n).prod (ν' n)) L :=
  trans (ν := fun n => (ν n).prod (μ' n)) (h.imp (.of_forall fun _ _ _ h => by simpa using h.prod (.refl _)))
    (h'.imp (.of_forall fun _ _ _ h => h.prod_right _))

/-- Polynomially many independent samples. -/
theorem iid (h : Indistinguishable μ ν L) (I : ℕ → Type) [∀ n, Fintype (I n)]
    (hI : PolyBounded fun n => Fintype.card (I n)) :
    Indistinguishable (fun n => (μ n).iid (I n)) (fun n => (ν n).iid (I n)) L :=
  h.reduce (.const 0) hI (.of_forall fun _ _ _ h => h.iid _)

end Indistinguishable

/-- The textbook definition: every family of circuits of polynomial size has negligible advantage. -/
theorem indistinguishable_iff_negligible {μ ν : ∀ n, Law (X n)} :
    Indistinguishable μ ν ↔ ∀ D : ∀ n, X n → F2, PolySize D →
      Negligible fun n => ((μ n).pr fun x => D n x = 1) - (ν n).pr fun x => D n x = 1 := by
  constructor
  · rintro h D ⟨s, hs, circ⟩
    exact negligible_iff.2 (Polynomially.of_reduces h (.linear (monotonic_indist μ ν) (monotonic_le _) (.const 0) hs
      (.const 1) (.of_forall fun n _ _ _ h => by simpa using h (D n) ((circ n).mono (by omega)))))
  · intro h c
    have best (n : ℕ) : ∃ D : X n → F2, HasCirc D (n ^ c) ∧
        (|((μ n).pr fun x => D x = 1) - (ν n).pr fun x => D x = 1| ≤ 1 / (n ^ c : ℕ) → μ n ≈[n ^ c, 1 / (n ^ c : ℕ)] ν n) := by
      by_contra none
      refine none ⟨fun _ => 0, (IsProj.const 0).hasCirc, fun _ D hD => by_contra fun bad => ?_⟩
      exact none ⟨D, hD, fun le => (bad le).elim⟩
    choose D circ enough using best
    exact Eventually.mono (negligible_iff.1 (h D ⟨_, PolyBounded.id.pow c, circ⟩) c) enough

end Cryptography
