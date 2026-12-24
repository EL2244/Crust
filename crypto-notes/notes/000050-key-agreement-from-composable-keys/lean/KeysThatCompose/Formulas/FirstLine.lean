import KeysThatCompose.Background.PublicInput
import KeysThatCompose.Derivations.Sharing
import KeysThatCompose.Formulas.Lines

/-!
# A formula that looks true hides Alice's bit

In Alice's opening, replace the second side of each literal that looks true by its first side. Eve does not notice any
one replacement. After all of them these literals are true, so the formula is true, and the bit is hidden perfectly.
-/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Cryptography Derivations Formula

-- A holding is a deeply nested table, so the term for its bits is long.
set_option synthInstance.maxSize 1024

variable {G X : Type} [Group G] [Finite G] [MulAction G X] {places : Finset Position} (Slot : Type)
  (H : ℕ → Subgroup G) (A : Formula G) (U : Finset (Share places))

/-- The sides of the literals of `A`, where those in `U` have their first side twice. -/
def sidesWithout (x : X) : Holding (Share places) (Points Slot X) :=
  fun v j => (meaning (S := Slot) H (A.labelOf v)).side (if v ∈ U then 0 else j) • point (S := Slot) x

/-- Alice's opening, made from the given sides. -/
def openWith (a : F2) (sides : Holding (Share places) (Points Slot X)) :
    Law (Holding (Share places) (Points Slot X)) :=
  shuffled (A.scheme places) (A.line (S := Slot) places H).masks a sides

/-- From a public block and a challenge, make an opening in which the challenge is the second side at the share `v`. -/
def plant (v : Share places) (a : F2) (p : X × X) : Law (X × Holding (Share places) (Points Slot X)) :=
  (openWith Slot H A a fun u j => if u = v ∧ j = 1 then point p.2 else sidesWithout Slot H A U p.1 u j).map
    fun held => (p.1, held)

variable {U} (ν : Law X)

/-- Either side of the literal at `v` leads to the opening in which that side comes second. -/
theorem masked_bind_plant {v : Share places} {U' : Finset (Share places)} (same : ∀ u ≠ v, u ∈ U' ↔ u ∈ U) (a : F2) :
    (masked ν (H (A.labelOf v).1) (if v ∈ U' then (A.labelOf v).2.1 else (A.labelOf v).2.2)).bind
      (plant Slot H A U v a) = withInput ν fun x => openWith Slot H A a (sidesWithout Slot H A U' x) := by
  rw [masked, Law.bind_bind]
  refine ν.bind_congr fun x => ?_
  rw [law_bind]
  refine Eq.trans (Law.bind_congr _ fun h => ?_) (Law.bind_const (unif (H (A.labelOf v).1)) _)
  refine congrArg (Law.map · fun held => (x, held)) ?_
  refine shuffled_congr (fun _ => isMask_meaning H _) fun u j => ?_
  by_cases planted : u = v ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := id planted
    rw [ite_eq_left planted, sidesWithout]
    split_ifs <;> exact masked_point ⟨h.1, mem_support_uniformIn.2 h.2, rfl⟩
  · rw [ite_eq_right planted, show sidesWithout Slot H A U x u j = sidesWithout Slot H A U' x u j by
      rcases F2.eq_zero_or_one j with rfl | rfl
      exacts [by simp only [sidesWithout, ite_self], by simp only [sidesWithout, same u fun eq => planted ⟨eq, rfl⟩]]]
    exact (isMask_meaning H _).masked_self _

variable {H A ν} [Finite Slot] [Bits X] {known : Finset (Literal G)} {S T : ℕ} {δ ε : ℝ}

theorem looksTrue_iff {P : Literal G} :
    LooksTrue H ν S ε P ↔ masked ν (H P.1) P.2.1 ≈[S, ε] masked ν (H P.1) P.2.2 := .rfl

theorem Formula.Holds.hides (holds : A.Holds (LooksTrue H ν (S + T) ε)) (covers : Covers places known A) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) (near : ∀ (U : Finset (Share places)) v a, HasNearCirc (plant (X := X) Slot H A U v a) T δ) :
    Hides ν (fun x => (A.line (S := Slot) places H).holding (point (S := Slot) x)) S
      (2 * Fintype.card (Share places) * (δ + ε + δ)) := by
  classical
  let hybrid (U : Finset (Share places)) (a : F2) :=
    withInput ν fun x => openWith Slot H A a (sidesWithout Slot H A U x)
  have replace (a : F2) (U : Finset (Share places)) (looks : ∀ v ∈ U, LooksTrue H ν (S + T) ε (A.labelOf v)) :
      hybrid ∅ a ≈[S, U.card * (δ + ε + δ)] hybrid U a := by
    induction U using Finset.induction_on with
    | empty => exact (Close.of_eq rfl (by simp)).indist
    | insert v U fresh ih =>
      rw [Finset.forall_mem_insert] at looks
      have before := masked_bind_plant Slot H A ν (U := U) (v := v) (U' := U) (fun _ _ => .rfl) a
      have after := masked_bind_plant Slot H A ν (U := U) (v := v) (U' := insert v U) (fun u ne => by simp [ne]) a
      rw [ite_eq_right fresh] at before
      rw [ite_eq_left (Finset.mem_insert_self v U)] at after
      have step := (near U v a).indist (looksTrue_iff.1 looks.1).symm
      rw [before, after] at step
      exact ((ih looks.2).trans step).mono le_rfl (by rw [Finset.card_insert_of_notMem fresh]; push_cast; linarith)
  obtain ⟨c, one, shares, support⟩ := holds.exists_shares (Close.of_eq rfl hε).indist
  let U : Finset (Share places) := {v | v.elim 0 (fun π => c π.1) = 1}
  have looks : ∀ v ∈ U, LooksTrue H ν (S + T) ε (A.labelOf v) := by
    rintro (_ | π) mem
    exacts [absurd (Finset.mem_filter.1 mem).2 zero_ne_one, support π (Finset.mem_filter.1 mem).2]
  have perfect : hybrid U 1 = hybrid U 0 := ν.bind_congr fun x => congrArg (Law.map · _) <|
    shuffled_eq_of_hiding (fun _ => isMask_meaning H _) (one ▸ covers.mem_scheme shares) (fun v share => by
      have mem : v ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ v, share⟩
      simpa only [sidesWithout, ite_eq_left mem] using (isMask_meaning H _).masked_self _) 1
  have few : (U.card : ℝ) * (δ + ε + δ) ≤ Fintype.card (Share places) * (δ + ε + δ) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 U.card_le_univ) (by positivity)
  have both := (perfect ▸ replace 1 U looks).trans (replace 0 U looks).symm
  exact both.mono le_rfl (by linarith)

end KeysThatCompose.Logic
