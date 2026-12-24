import ShallowCiphers.Background.Basic
import ShallowCiphers.Oracle.Circuits
import Shared.Cryptography.Ideal.Simulation

/-! # An oracle with two parts

The oracle of Theorem 12.1 has a random part R and a helper H. A circuit sees only its answers to short queries, and these
form a finite table. `HasQueries f T` says that f is found by reading T entries of a table, one after the other. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography

/-- The strings of fewer than L bits. -/
abbrev Short (L : ℕ) : Type := Σ l : Fin L, Str l

namespace Oracle

/-- The answers to the queries of fewer than L bits. -/
def below (O : Oracle) (L : ℕ) : Short L → F2 := fun q => O.ask q.1 q.2

/-- The oracle that gives these answers, and 0 on longer queries. -/
def extend {L : ℕ} (R : Short L → F2) : Oracle := ⟨fun l z => if h : l < L then R ⟨⟨l, h⟩, z⟩ else 0⟩

theorem extend_below (R : Oracle) {L : ℕ} : ∀ l < L, ∀ z, (extend (R.below L)).ask l z = R.ask l z :=
  fun _ short _ => dite_eq_left short

/-- The oracle that answers 0z with R(z) and 1z with H(z). -/
def join (R H : Oracle) : Oracle where
  ask
    | 0, _ => 0
    | l + 1, z => if z 0 = 0 then R.ask l (Fin.tail z) else H.ask l (Fin.tail z)

theorem join_zero (R H : Oracle) (l : ℕ) (z : Str l) : (join R H).ask (l + 1) (Fin.cons 0 z) = R.ask l z := by simp [join]

theorem join_one (R H : Oracle) (l : ℕ) (z : Str l) : (join R H).ask (l + 1) (Fin.cons 1 z) = H.ask l z := by simp [join]

theorem hasCirc_left (R H : Oracle) (l : ℕ) : (join R H).HasCirc (R.ask l) (l + 2) :=
  ((HasCirc.ask (l + 1)).comp_proj (f := fun z : Str l => Fin.cons 0 z) (by fun_prop)).congr
    fun z => (join_zero R H l z).symm

theorem hasCirc_right (R H : Oracle) (l : ℕ) : (join R H).HasCirc (H.ask l) (l + 2) :=
  ((HasCirc.ask (l + 1)).comp_proj (f := fun z : Str l => Fin.cons 1 z) (by fun_prop)).congr
    fun z => (join_one R H l z).symm

/-- A query to the whole oracle is at most one query to its random part. -/
theorem hasQueries_join {L : ℕ} (H : Oracle) : ∀ l z, HasQueries (fun ω : Short L → F2 => (join (extend ω) H).ask l z) 1
  | 0, _ => .const 0
  | l + 1, z => by
    refine HasQueries.map (f := fun ω => (extend ω).ask l (Fin.tail z)) ?_
      fun b => if z 0 = 0 then b else H.ask l (Fin.tail z)
    by_cases short : l < L <;> simp only [extend, short, dite_true, dite_false]
    exacts [.query _, .const 0]

/-- Short queries to the whole oracle are short queries to its parts. -/
theorem join_congr {R R' H H' : Oracle} {L : ℕ} (left : ∀ l < L, ∀ z, R.ask l z = R'.ask l z)
    (right : ∀ l < L, ∀ z, H.ask l z = H'.ask l z) : ∀ l < L, ∀ z, (join R H).ask l z = (join R' H').ask l z
  | 0, _, _ => rfl
  | l + 1, _, _ => if_congr .rfl (left l (by omega) _) (right l (by omega) _)

theorem join_below (R H : Oracle) (L : ℕ) :
    (join (extend (R.below L)) (extend (H.below L))).below L = (join R H).below L :=
  funext fun q => join_congr R.extend_below H.extend_below q.1 q.1.2 q.2

end Oracle
end ShallowCiphers
