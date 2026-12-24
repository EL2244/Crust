import Shared.Complexity.Math.Counting
import VariableDensity.Reduction.Tables.Row

/-!
# The tables of the wrong guesses look uniform (Sections 2.4 and 4.7)

A key occurs in its own masks, and otherwise only in a lock or in an earlier table of its chain. For a wrong guess the lock
reveals nothing. So we can work down each chain and replace the masks by coin flips, one key after the other: when a key's
turn comes, the tables that hand it over have already been overwritten.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Finset Function

variable {Time State Block Guess Locks : Type} [Fintype Time] [Fintype State] [Fintype Guess] [Bits Locks] {w l : ℕ}

/-- The number of gates that compute one entry from the inputs. It is a sum of about `2 w l` comparisons of `l` bits. -/
def entryCost (w l : ℕ) : ℕ := 2 * ((w * l + 1) * (l + 1)) + 3

theorem hasCirc_term (p : Fin w × Fin l) (α : Str l) :
    HasCirc (fun x : Strings w l => if stringAt x p = α then (1 : F2) else 0) l := by
  have wires : IsProj fun x : Strings w l => stringAt x p := by unfold stringAt; fun_prop
  simpa using (hasCirc_eq_const α).comp_proj wires

theorem hasCirc_F (k : Strings w l) : HasCirc (F k) (w * l * (l + 1)) := by
  simpa using (HasCirc.sum univ fun p _ => hasCirc_term p (stringAt k p)).congr (F_eq_sum_terms k)

namespace Program
variable (P : Program Time State Block Guess Locks w l)

omit [Fintype Time] [Fintype Guess] in
theorem hasCirc_unmasked (κ : Keys Time Guess w l) (locks : Locks) (pad : Node Time State l → F2) (v : Node Time State l)
    (y : Guess) : HasCirc (fun x => P.unmasked κ locks x pad v y) ((w * l + 1) * (l + 1) + 1) := by
  have path : ∀ π, HasCirc (fun x => P.contribution x pad π) l
    | (_, none) => (IsProj.const _).hasCirc
    | (v, some p) => (hasCirc_term p v.index).comp_proj (.apply v.state)
  simpa [unmasked] using ((IsProj.const (pad v)).hasCirc (s := 0)).add
    (HasCirc.sum univ fun q _ => path (P.step κ (P.read v y locks) v y q))

/-! ## One key -/

section
variable [DecidableEq Time] [DecidableEq Guess] (noise : Time × Guess × Str l → Law F2) (a : Time × Guess × Str l)
  (κ : Keys Time Guess w l) (locks : Locks)

/-- A row whose inputs, and whose masks under the key number `a`, are samples from `μ`. -/
def rowFrom (μ : Law (Strings w l × F2)) : Law (Row Time State Guess l) :=
  (unif (Node Time State l → F2)).bind fun pad =>
    (Law.pi fun i : Node Time State l × Guess => noise (i.1.key i.2)).bind fun e =>
      (μ.iid State).map fun z => (fun i => P.unmasked κ locks (fun c => (z c).1) pad i.1 i.2 +
        if i.1.key i.2 = a then (z i.1.state).2 else F (κ (i.1.key i.2)) (z i.1.state).1 + e i, pad P.start)

theorem fromSamples_rowFrom :
    FromSamples (P.rowFrom noise a κ locks) (Fintype.card (Node Time State l × Guess) * entryCost w l) := by
  refine .coins _ fun pad => .coins _ fun e => .of_circuit ?_
    ((IsProj.id.prodMk (.const (pad P.start))).comp_circ (.pi_const fun i => ?_))
  · exact (Fintype.card_le_of_injective (fun c => ((⟨a.1, c, 0⟩ : Node Time State l), a.2.1))
      fun _ _ same => congrArg (·.1.state) same).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have mask : HasCirc (fun z : State → Strings w l × F2 =>
      if i.1.key i.2 = a then (z i.1.state).2 else F (κ (i.1.key i.2)) (z i.1.state).1 + e i)
      (w * l * (l + 1) + 0 + len F2) := by
    split_ifs
    · exact IsProj.hasCirc (by fun_prop)
    · exact ((hasCirc_F _).comp_proj (by fun_prop)).add (IsProj.const _).hasCirc
  refine (((P.hasCirc_unmasked κ locks pad i.1 i.2).comp_proj (by fun_prop)).add mask).mono ?_
  rw [entryCost, len_F2, add_one_mul]
  omega

variable {noise a κ} in
/-- Samples for a key `k` give a row with `k` as key number `a`, provided that every entry that hands this key over has been
overwritten. -/
theorem rowFrom_sample (k : Strings w l) (χ : Law F2)
    (hidden : ∀ b v y, P.step (update κ a k) b v y = P.step κ b v y ∨ v.key y ≠ a ∧ noise (v.key y) = unif F2) :
    P.rowFrom noise a κ locks (sample (F k) χ) = P.row (update noise a χ) (update κ a k) locks := by
  let newNoise := Law.pi fun i : Node Time State l × Guess => update noise a χ (i.1.key i.2)
  let entries (κ' : Keys Time Guess w l) (x pad) (e : Node Time State l × Guess → F2) (i : Node Time State l × Guess) :=
    P.unmasked κ' locks x pad i.1 i.2 + F (update κ a k (i.1.key i.2)) (x i.1.state) + e i
  have unseen (x pad) : newNoise.map (entries κ x pad) = newNoise.map (entries (update κ a k) x pad) := by
    refine (Law.pi_map _ fun i e => _ + e).symm.trans
      (Eq.trans (congrArg Law.pi (funext fun i => ?_)) (Law.pi_map _ fun i e => _ + e))
    rcases hidden (P.read i.1 i.2 locks) i.1 i.2 with same | ⟨other, overwritten⟩
    · simp only [unmasked, same]
    · simp only [update_of_ne other, overwritten, unif_map, law_add_left]
  have split := pi_ite (fun i : Node Time State l × Guess => i.1.key i.2 = a) (·.1.state) (fun c => (⟨a.1, c, a.2.2⟩, a.2.1))
    (fun _ => rfl) (by rintro _ rfl; rfl) χ fun i => noise (i.1.key i.2)
  calc _ = (unif _).bind fun x => (unif _).bind fun pad => (newNoise.map (entries κ x pad)).map (·, pad P.start) := by
        rw [Law.bind_comm]
        refine Law.bind_congr _ fun pad => (Law.bind_comm _ _ _).trans ?_
        simp only [sample_iid, newNoise, update_apply, split, Law.bind_bind, Law.map_bind, Law.bind_map, Law.map_map]
        refine Law.bind_congr _ fun x => Law.bind_congr _ fun d => Law.map_congr _ fun e => Prod.ext (funext fun i => ?_) rfl
        simp only [entries, update_apply]
        split_ifs <;> exact (add_assoc ..).symm
    _ = _ := by simp only [unseen]; rfl

variable {noise a} in
/-- **If a key occurs only in its masks, then these can be replaced by coin flips,** since the rows can be made from samples
for this key. -/
theorem rows_indist_update {ι : Type} [Fintype ι] {χ : Law F2} {S S' : ℕ} {ε : ℝ}
    (masks : LooksRandom (unif (Strings w l)) F χ S ε) {lock : Keys Time Guess w l → Law Locks}
    (size : S' + Fintype.card ι * (Fintype.card (Node Time State l × Guess) * entryCost w l) ≤ S)
    (unlocked : ∀ κ k, lock (update κ a k) = lock κ)
    (hidden : ∀ κ k b v y, P.step (update κ a k) b v y = P.step κ b v y ∨ v.key y ≠ a ∧ noise (v.key y) = unif F2) :
    P.rows ι lock (update noise a χ) ≈[S', ε] P.rows ι lock (update noise a (unif F2)) := by
  have simulate (χ' : Law F2) : P.rows ι lock (update noise a χ') = (unif _).bind fun κ => (lock κ).bind fun locks =>
      (unif _).bind fun k => (P.rowFrom noise a κ locks (sample (F k) χ')).iid ι := by
    rw [rows, unif_bind_update (K := fun _ => Strings w l) a]
    simp only [unlocked, P.rowFrom_sample _ _ _ (hidden _ _)]
    exact Law.bind_congr _ fun κ => Law.bind_comm _ _ _
  simp only [simulate, sample_unif, Law.bind_const]
  exact .bind _ fun κ => .bind _ fun locks => masks.indist (.pi fun _ => P.fromSamples_rowFrom noise a κ locks) size

end

/-! ## All keys, in the order of the chains -/

/-- **The tables of the wrong guesses look uniform.** If the locks depend only on the keys of the guesses that are kept, then
all other tables can be overwritten with coin flips. Pseudorandomness is used once for each key. -/
theorem rows_indist_keeping {ι : Type} [Fintype ι] {χ : Law F2} {S S' : ℕ} {ε : ℝ}
    (masks : LooksRandom (unif (Strings w l)) F χ S ε) {lock : Keys Time Guess w l → Law Locks} (kept : Block → Guess → Prop)
    (secrecy : ∀ κ κ', (∀ t y α, kept (P.block t) y → κ (t, y, α) = κ' (t, y, α)) → lock κ = lock κ')
    (size : S' + Fintype.card ι * (Fintype.card (Node Time State l × Guess) * entryCost w l) ≤ S) :
    P.rows ι lock (fun _ => χ) ≈[S', Fintype.card (Time × Guess × Str l) * ε] P.rows ι lock (P.keeping kept χ) := by
  classical
  obtain ⟨order, chains⟩ := P.chains
  let noise (done : Finset (Time × Guess × Str l)) (a) := if a ∈ done then P.keeping kept χ a else χ
  suffices all : P.rows ι lock (fun _ => χ) ≈[S', #(univ : Finset (Time × Guess × Str l)) * ε] P.rows ι lock (noise univ) by
    simpa only [noise, mem_univ, ite_true, card_univ] using all
  refine rank_induction (fun a => order a.1)
    (P := fun done => P.rows ι lock (fun _ => χ) ≈[S', #done * ε] P.rows ι lock (noise done))
    (by simpa [noise] using Indist.refl _) fun a done new earlier sofar => ?_
  have before : noise done = update (noise done) a χ := (update_eq_self_iff.2 (ite_eq_right new).symm).symm
  have after : noise (insert a done) = update (noise done) a (P.keeping kept χ a) := funext fun a' => by
    by_cases same : a' = a <;> simp [noise, same]
  rw [card_insert_of_notMem new, Nat.cast_succ, add_one_mul, after]
  refine sofar.trans ?_
  by_cases right : kept (P.block a.1) a.2.1
  · rw [show P.keeping kept χ a = χ from ite_eq_left right, ← before]
    exact (Indist.refl _).mono le_rfl masks.nonneg
  conv_lhs => rw [before]
  rw [show P.keeping kept χ a = unif F2 from ite_eq_right right]
  refine P.rows_indist_update masks size (fun κ k => ?_) fun κ k b v y => ?_
  -- The guess is wrong, so the locks do not depend on the key.
  · exact secrecy _ _ fun t y α h => update_of_ne (by rintro rfl; exact right h) _ _
  -- A table that hands the key over comes earlier in its chain, so it has been overwritten.
  by_cases hands : P.block a.1 = P.block v.time ∧ order v.time < order a.1 ∧ a.2.1 = y
  · obtain ⟨block, later, rfl⟩ := hands
    exact .inr ⟨fun same => later.ne (congrArg (order ·.1) same), (ite_eq_left (earlier _ later)).trans (ite_eq_right (block ▸ right))⟩
  · exact .inl (chains _ _ _ _ _ fun t α block later => update_of_ne (by rintro rfl; exact hands ⟨block, later, rfl⟩) _ _)

end Program
end VariableDensity
