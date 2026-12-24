import LearningDnf.Identity.Defs
import LearningDnf.Identity.Tools

/-! # Teams of blocks, and sums of single lookups -/

noncomputable section
namespace LearningDnf.Identity
open Pke Finset Function

variable {K f T : ℕ} {R B : Type}

/-- A division of T blocks into teams r ∈ R, each indexed by B. One team's blocks can be replaced without touching the
others. -/
structure Teams (R B : Type) (f T : ℕ) : Type where
  slot : R → B → Fin T
  distinct : ∀ r, Injective (slot r)
  replace : R → (Fin T → V f) → (B → V f) → Fin T → V f
  replace_self : ∀ r y, replace r y (fun b => y (slot r b)) = y
  ignores : ∀ r b, Ignores (slot r b) (replace r)
  replace_other : ∀ {r r'}, r' ≠ r → ∀ y u b, replace r y u (slot r' b) = y (slot r' b)

def Teams.team (τ : Teams R B f T) (r : R) (y : Fin T → V f) : B → V f := fun b => y (τ.slot r b)

def Teams.ofEquiv [DecidableEq R] (e : Fin T ≃ R × B) : Teams R B f T where
  slot r b := e.symm (r, b)
  distinct _ _ _ h := (Prod.mk.inj (e.symm.injective h)).2
  replace r y u p := if (e p).1 = r then u (e p).2 else y p
  replace_self r y := funext fun p => by
    by_cases h : (e p).1 = r
    · subst h; simp
    · simp [h]
  ignores r b y y' same := funext fun u => funext fun p =>
    ite_congr rfl (fun _ => rfl) fun ne => same p fun (h : p = _) => ne (by simp [h])
  replace_other ne y u b := by simp [ne]

/-- A bit that depends on the K tables, the K pointers and the blocks. -/
abbrev Quantity (K f T : ℕ) : Type := (Fin K → V f → (Fin T → V f) → F2) → (Fin K → V f) → (Fin T → V f) → F2

/-- F is a single lookup: it reads the pointers only through a linear view of m bits, and the tables through a circuit
of size s. The view does not depend on the teams that are still free. -/
structure IsLookup (τ : Teams R B f T) (free : Finset R) (m s : ℕ) (F : Quantity K f T) : Prop where
  circuit : ∀ q y, HasCirc (fun S => F S q y) s
  view : ∃ view : (Fin T → V f) → (Fin K → V f) →ₗ[F2] V m,
    (∀ r ∈ free, ∀ y u, view (τ.replace r y u) = view y) ∧ ∀ S y, FactorsThrough (fun q => F S q y) (view y)

variable {τ : Teams R B f T} {free : Finset R} {m m' s s' N N' : ℕ} {F F' : Quantity K f T}

theorem IsLookup.const (c : F2) : IsLookup (K := K) τ free m s fun _ _ _ => c :=
  ⟨fun _ _ => (IsProj.const c).hasCirc, fun _ => 0, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem IsLookup.mono (h : IsLookup τ free m s F) (longer : m ≤ m') (larger : s ≤ s') : IsLookup τ free m' s' F := by
  obtain ⟨circuit, view, ignores, determines⟩ := h
  obtain ⟨pack, unpack, inverse⟩ := exists_packing (V m) (m := m') (by simpa using longer)
  exact ⟨fun q y => (circuit q y).mono larger, fun y => pack ∘ₗ view y, fun r hr y u => by simp only [ignores r hr],
    fun S y _ _ same => determines S y (LeftInverse.injective inverse same)⟩

/-- F is a sum of at most N single lookups and at most N cylinder intersections. -/
def Splits (τ : Teams R B f T) (m s N : ℕ) (F : Quantity K f T) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (L : I → Quantity K f T), Fintype.card I ≤ N ∧ (∀ i, IsLookup τ ∅ m s (L i)) ∧
    ∀ S q, IsCylinderSum N fun y => F S q y + ∑ i, L i S q y

theorem IsLookup.splits (h : IsLookup τ ∅ m s F) : Splits τ m s 1 F :=
  ⟨Unit, inferInstance, fun _ => F, by simp, fun _ => h,
    fun S q => IsCylinderSum.zero.congr fun y => by simpa using ZModModule.add_self (F S q y)⟩

theorem Splits.zero (h : ∀ S q y, F S q y = 0) : Splits τ m s N F :=
  ⟨Empty, inferInstance, nofun, by simp, nofun, fun S q => IsCylinderSum.zero.congr fun y => by simp [h]⟩

theorem Splits.mono (h : Splits τ m s N F) (longer : m ≤ m') (larger : s ≤ s') (more : N ≤ N') : Splits τ m' s' N' F :=
  let ⟨I, _, L, few, lookups, rest⟩ := h
  ⟨I, _, L, few.trans more, fun i => (lookups i).mono longer larger, fun S q => (rest S q).mono more⟩

theorem Splits.sum {J : Type} [Fintype J] {G : J → Quantity K f T} (h : ∀ j, Splits τ m s N (G j))
    (rest : ∀ S q, IsCylinderSum N' fun y => F S q y + ∑ j, G j S q y) : Splits τ m s (Fintype.card J * N + N') F := by
  choose I _ L few lookups rests using h
  refine ⟨Σ j, I j, inferInstance, fun p => L p.1 p.2, ?_, fun p => lookups p.1 p.2,
    fun S q => ((IsCylinderSum.sum univ fun j _ => rests j S q).add (rest S q)).congr fun y => ?_⟩
  · rw [Fintype.card_sigma]
    exact (sum_le_sum fun j _ => few j).trans (by simp)
  · rw [Fintype.sum_sigma, sum_add_distrib, add_comm (F S q y) (∑ j, G j S q y), add_add_add_comm, ZModModule.add_self,
      zero_add, add_comm]

/-- A splitting of the product of the lookups is an identity. -/
theorem Splits.identity {μ r size : ℕ} (h : Splits τ μ (2 ^ size) (2 ^ r) fun S q y => ∏ k : Fin K, S k (q k) y) :
    Nonempty (Identity K f T μ r size) := by
  classical
  obtain ⟨I, _, L₀, few, lookups₀, rest⟩ := h
  let e : V r ≃ I ⊕ Fin (2 ^ r - Fintype.card I) := Fintype.equivOfCardEq (by simp; omega)
  let L : I ⊕ Fin (2 ^ r - Fintype.card I) → Quantity K f T := Sum.elim L₀ fun _ _ _ _ => 0
  have lookups : ∀ i, IsLookup τ ∅ μ (2 ^ size) (L i) := Sum.rec lookups₀ fun _ => IsLookup.const 0
  choose view _ determines using fun i => (lookups i).view
  refine ⟨{
    digest i := view (e i)
    table S i y d := L (e i) S (invFun (view (e i) y) d) y
    circuit := .pi fun i => .pi fun y => .pi fun d => localCirc_F2.2 ((lookups _).circuit _ y)
    remainder S q := (rest S q).congr fun y => congrArg _ ?_ }⟩
  refine (sum_congr rfl fun i _ => determines (e i) S y (invFun_eq ⟨q, rfl⟩)).trans ?_
  rw [e.sum_comp fun i => L i S q y, Fintype.sum_sum_type]
  simp [L]

end LearningDnf.Identity
