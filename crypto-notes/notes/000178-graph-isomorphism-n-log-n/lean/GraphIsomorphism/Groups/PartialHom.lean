import Shared.Algebra.Groups.AlternatingSimple
import Shared.Algebra.Groups.Index

/-!
# Homomorphisms that are defined on a subgroup

Most of the group theory in the paper follows one simple quotient `T` of a subgroup, and asks of other subgroups whether
they map onto `T` or to the identity. We write the quotient map as a relation, so that all these subgroups stay
subgroups of one ambient group.
-/

noncomputable section

namespace GraphIsomorphism

open Subgroup (normalizer le_normalizer)

variable {A B T : Type} [Group A] [Group B] [Group T] {G H K L : Subgroup A} {g h : A} {s t : T}

theorem le_normalizer_inf (n : H ≤ normalizer K) (n' : H ≤ normalizer L) : H ≤ normalizer (K ⊓ L : Subgroup A) :=
  (le_inf n n').trans Subgroup.inf_normalizer_le_normalizer_inf

section
open MulAction
variable {X : Type} [MulAction A X] {S : Subgroup A} {p : X}

/-- The kernel of `H` on the orbit of a point whose stabilizer is `S`. -/
def core (S H : Subgroup A) : Subgroup A where
  carrier := {g | g ∈ H ∧ ∀ h ∈ H, h * g * h⁻¹ ∈ S}
  one_mem' := ⟨H.one_mem, fun h _ => by simp⟩
  mul_mem' hg hk := ⟨H.mul_mem hg.1 hk.1, fun h hh => by simpa [mul_assoc] using S.mul_mem (hg.2 h hh) (hk.2 h hh)⟩
  inv_mem' hg := ⟨H.inv_mem hg.1, fun h hh => by simpa [mul_assoc] using S.inv_mem (hg.2 h hh)⟩

theorem core_le : core S H ≤ H := fun _ h => h.1

theorem core_le_left : core S H ≤ S := fun _ h => by simpa using h.2 1 H.one_mem

theorem le_normalizer_core : H ≤ normalizer (core S H) := Subgroup.le_normalizer_iff.2 fun g hg k hk =>
  ⟨(le_normalizer hg k).1 hk.1, fun h hh => by simpa [mul_assoc] using hk.2 _ (H.mul_mem hh hg)⟩

theorem mem_core_stabilizer : g ∈ core (stabilizer A p) H ↔ g ∈ H ∧ ∀ h ∈ H, g • h • p = h • p := by
  refine and_congr_right fun _ => ⟨fun e h hh => ?_, fun e h hh => ?_⟩
  · simpa [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] using e _ (H.inv_mem hh)
  · rw [mem_stabilizer_iff, mul_smul, mul_smul, e _ (H.inv_mem hh), smul_inv_smul]

end

/-- A homomorphism from a subgroup of `A` to `T`. -/
structure PartialHom (A T : Type) [Group A] [Group T] where
  /-- The homomorphism is defined at the first argument, and its value is the second. -/
  Maps : A → T → Prop
  one : Maps 1 1
  mul {g h : A} {s t : T} : Maps g s → Maps h t → Maps (g * h) (s * t)
  inv {g : A} {s : T} : Maps g s → Maps g⁻¹ s⁻¹
  eq_one {t : T} : Maps 1 t → t = 1

namespace PartialHom

variable (ψ : PartialHom A T)

theorem unique (hs : ψ.Maps g s) (ht : ψ.Maps g t) : s = t :=
  inv_mul_eq_one.1 (ψ.eq_one (by simpa using ψ.mul (ψ.inv hs) ht))

/-- The subgroup on which `ψ` is defined. -/
def domain : Subgroup A where
  carrier := {g | ∃ t, ψ.Maps g t}
  one_mem' := ⟨1, ψ.one⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, ψ.mul h h'⟩
  inv_mem' := fun ⟨_, h⟩ => ⟨_, ψ.inv h⟩

/-- The kernel. -/
def ker : Subgroup A where
  carrier := {g | ψ.Maps g 1}
  one_mem' := ψ.one
  mul_mem' h h' := by simpa using ψ.mul h h'
  inv_mem' h := by simpa using ψ.inv h

/-- The values on the elements of `H`. -/
def image (H : Subgroup A) : Subgroup T where
  carrier := {t | ∃ g ∈ H, ψ.Maps g t}
  one_mem' := ⟨1, H.one_mem, ψ.one⟩
  mul_mem' := fun ⟨_, m, h⟩ ⟨_, m', h'⟩ => ⟨_, H.mul_mem m m', ψ.mul h h'⟩
  inv_mem' := fun ⟨_, m, h⟩ => ⟨_, H.inv_mem m, ψ.inv h⟩

/-- `ψ(H) = T`. -/
def Onto (H : Subgroup A) : Prop := ∀ t, ∃ g ∈ H, ψ.Maps g t

/-- `ψ(H) = 1`. -/
def Kills (H : Subgroup A) : Prop := ∀ g ∈ H, ∀ t, ψ.Maps g t → t = 1

/-- First `φ`, then `ψ`. -/
def comp (φ : PartialHom B A) : PartialHom B T where
  Maps b t := ∃ g, φ.Maps b g ∧ ψ.Maps g t
  one := ⟨1, φ.one, ψ.one⟩
  mul := fun ⟨_, h, k⟩ ⟨_, h', k'⟩ => ⟨_, φ.mul h h', ψ.mul k k'⟩
  inv := fun ⟨_, h, k⟩ => ⟨_, φ.inv h, ψ.inv k⟩
  eq_one := fun ⟨_, h, k⟩ => ψ.eq_one (φ.eq_one h ▸ k)

/-- If `ψ` kills the kernel of `φ` on `H`, then it factors through `φ`. -/
def through (φ : PartialHom A B) (H : Subgroup A) (kills : ψ.Kills (H ⊓ φ.ker)) : PartialHom B T where
  Maps b t := ∃ g ∈ H, φ.Maps g b ∧ ψ.Maps g t
  one := ⟨1, H.one_mem, φ.one, ψ.one⟩
  mul := fun ⟨_, m, h, k⟩ ⟨_, m', h', k'⟩ => ⟨_, H.mul_mem m m', φ.mul h h', ψ.mul k k'⟩
  inv := fun ⟨_, m, h, k⟩ => ⟨_, H.inv_mem m, φ.inv h, ψ.inv k⟩
  eq_one := fun ⟨g, m, h, k⟩ => kills g ⟨m, h⟩ _ k

/-- A homomorphism that is defined everywhere. -/
def total (f : A →* T) : PartialHom A T where
  Maps g t := f g = t
  one := map_one f
  mul h h' := by rw [map_mul, h, h']
  inv h := by rw [map_inv, h]
  eq_one h := by rw [← h, map_one]

/-- The identity of a subgroup. -/
def into (H : Subgroup A) : PartialHom A H where
  Maps g h := h.1 = g
  one := rfl
  mul h h' := by rw [← h, ← h']; rfl
  inv h := by rw [← h]; rfl
  eq_one h := Subtype.ext h

/-- On a subgroup of its domain, `ψ` is an ordinary homomorphism. -/
theorem exists_hom (le : H ≤ ψ.domain) : ∃ f : H →* T, ∀ h : H, ψ.Maps h.1 (f h) := by
  have ex (h : H) : ∃ t, ψ.Maps h.1 t := le h.2
  choose f hf using ex
  exact ⟨.mk' f fun g h => ψ.unique (hf (g * h)) (ψ.mul (hf g) (hf h)), hf⟩

/-- The order of the image times the order of the kernel. -/
theorem card_image_mul_card_ker (le : H ≤ ψ.domain) : Nat.card (ψ.image H) * Nat.card ↥(H ⊓ ψ.ker) = Nat.card H := by
  obtain ⟨f, hf⟩ := ψ.exists_hom le
  have range : f.range = ψ.image H := Subgroup.ext fun t =>
    ⟨fun ⟨g, e⟩ => ⟨g, g.2, e ▸ hf g⟩, fun ⟨g, hg, e⟩ => ⟨⟨g, hg⟩, ψ.unique (hf _) e⟩⟩
  have ker : f.ker = (H ⊓ ψ.ker).subgroupOf H := Subgroup.ext fun g =>
    ⟨fun e : f g = 1 => ⟨g.2, show ψ.Maps g 1 from e ▸ hf g⟩, fun h => ψ.unique (hf g) h.2⟩
  rw [← range, ← Subgroup.index_ker, ker]
  exact Subgroup.relIndex_mul_card inf_le_left

variable {ψ}

theorem image_mono (le : H ≤ K) : ψ.image H ≤ ψ.image K := fun _ ⟨g, m, h⟩ => ⟨g, le m, h⟩

theorem Onto.mono (onto : ψ.Onto H) (le : H ≤ K) : ψ.Onto K := fun t => image_mono le (onto t)

theorem Kills.mono (kills : ψ.Kills K) (le : H ≤ K) : ψ.Kills H := fun g hg => kills g (le hg)

theorem Onto.not_kills [Nontrivial T] (onto : ψ.Onto H) : ¬ψ.Kills H := fun kills =>
  let ⟨t, ht⟩ := exists_ne (1 : T)
  let ⟨g, hg, maps⟩ := onto t
  ht (kills g hg t maps)

/-- The image of a normal subgroup in a simple group is trivial or everything. -/
theorem Onto.kills_or_onto [IsSimpleGroup T] (onto : ψ.Onto H) (n : H ≤ normalizer K) : ψ.Kills K ∨ ψ.Onto K := by
  have normal : (ψ.image K).Normal := ⟨fun s ⟨k, hk, maps⟩ t =>
    let ⟨h, hh, maps'⟩ := onto t
    ⟨_, (n hh k).1 hk, ψ.mul (ψ.mul maps' maps) (ψ.inv maps')⟩⟩
  exact normal.eq_bot_or_eq_top.imp (fun e g hg t maps => Subgroup.mem_bot.1 (e.le ⟨g, hg, maps⟩))
    fun e t => e.ge (Subgroup.mem_top t)

/-- If two subgroups map onto a perfect group, then so does their commutator. -/
theorem Onto.commutator (perfect : commutator T = ⊤) (hK : ψ.Onto K) (hL : ψ.Onto L) : ψ.Onto ⁅K, L⁆ := fun t => by
  refine (Subgroup.commutator_le (H₃ := ψ.image ⁅K, L⁆)).2 (fun s _ t _ => ?_) (perfect.ge (Subgroup.mem_top t))
  obtain ⟨k, hk, m⟩ := hK s
  obtain ⟨l, hl, m'⟩ := hL t
  exact ⟨_, Subgroup.commutator_mem_commutator hk hl, ψ.mul (ψ.mul (ψ.mul m m') (ψ.inv m)) (ψ.inv m')⟩

/-- **Lemma 5.1** for two subgroups that normalize each other. -/
theorem Onto.inf (perfect : _root_.commutator T = ⊤) (hK : ψ.Onto K) (hL : ψ.Onto L) (n : L ≤ normalizer K)
    (n' : K ≤ normalizer L) : ψ.Onto (K ⊓ L) :=
  (hK.commutator perfect hL).mono <|
    le_inf (Subgroup.le_normalizer_iff_commutator_le_left.1 n) (Subgroup.le_normalizer_iff_commutator_le_right.1 n')

/-- **Lemma 5.1.** The intersection of all the normal subgroups that map onto a perfect group still maps onto it. -/
theorem Onto.exists_least [Finite A] (perfect : _root_.commutator T = ⊤) (onto : ψ.Onto L) :
    ∃ R ≤ L, ψ.Onto R ∧ ∀ K ≤ L, L ≤ normalizer K → ψ.Onto K → R ≤ K := by
  obtain ⟨R, le, ⟨n, hR⟩, least⟩ :=
    exists_minimal_le_of_wellFoundedLT (fun R : Subgroup A => L ≤ normalizer R ∧ ψ.Onto R) L ⟨le_normalizer, onto⟩
  refine ⟨R, le, hR, fun K le' n' hK => ?_⟩
  exact (least ⟨le_normalizer_inf n n', hR.inf perfect hK (le'.trans n) (le.trans n')⟩ inf_le_left).trans inf_le_right

end PartialHom

end GraphIsomorphism
