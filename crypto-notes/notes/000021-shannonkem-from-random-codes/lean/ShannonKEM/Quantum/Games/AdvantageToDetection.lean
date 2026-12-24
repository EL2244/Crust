import ShannonKEM.Quantum.Games.Averages
import ShannonKEM.Quantum.Watching.Detector
import ShannonKEM.Quantum.Watching.FirstDetection
import ShannonKEM.Quantum.Watching.Strengths
/-!
# From the advantage to an event

Give the attacker the real keys, and add uniform strings to the values of the final hash from which
they came. To her this is the game with uniform keys. The two hash functions differ only at the
pre-keys of the challenges, so by one-way to hiding she can be caught hashing a pre-key.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Sum Function Params Watching
variable {L : QuantumLevel} {S : ℕ} (X : L.params.Implementation)

theorem QuantumLevel.IsSpecified.ordinary (hL : L.IsSpecified) : L.queries.IsOrdinary :=
  ⟨rfl, fun k => by rcases hL with rfl | rfl | rfl <;> cases k <;> decide, ⟨(0 : Fin 1088)⟩⟩

/-- A program with two flags: one for its target, and one for the other targets. -/
abbrev QuantumLevel.Detector (L : QuantumLevel) (S : ℕ) : Type 1 :=
  QuantumProgram (L.queries.flagged 2) (L.params.Challenge S) Unit

/-- A detector, as an observer. -/
def detecting (D : L.Detector S) : L.Observer S := fun O F => D.accepts (withFlags O (F ∘ Fin.castSucc))

/-- `D` accepts if its first detection in a run of `E` is of its target. -/
def Watches (D : L.Detector S) (E : L.Attacker S) (z : ℝ) : Prop :=
  ∀ O (F : Fin 2 → L.queries.QuerySet) A x, (∀ k q, A k q ↔ F 0 k q ∨ F 1 k q) →
    (∀ k q, F 0 k q → ¬ F 1 k q) → D.accepts (withFlags O F) x = caught E z O A (F 0) x

namespace Watches
variable {D : L.Detector S} {E : L.Attacker S} {z : ℝ} (h : Watches D E z)
include h

theorem silent (O : L.queries.Oracles) (B x) : D.accepts (withFlags O ![fun _ _ => False, B]) x = 0 :=
  (h O _ _ x (fun _ _ => Iff.rfl) fun _ _ => False.elim).trans (caught_noQuery E O _ x)

theorem all (st : L.params.Stage S) (O x) : detecting D O (st.flags X .all) x =
    caught E z O (fun k q => ∃ s, st.usesPreKey X s k q) (fun k q => ∃ s, st.usesPreKey X s k q) x :=
  h O _ _ x (fun _ _ => (or_iff_left id).symm) fun _ _ _ => id

/-- A detection belongs to some challenge. -/
theorem play_all_le (hz : 0 ≤ z ∧ z ≤ 1) (real : Bool) (st : L.params.Stage S) :
    play X (detecting D) .all real st ≤ ∑ n, play X (detecting D) (.one n) real st := by
  simp only [play, ← Law.ex_sum]
  refine Law.ex_mono _ fun final => Law.ex_mono _ fun random => ?_
  rw [h.all]
  refine (caught_le_sum E _ _ _ hz (st.usesPreKey X)).trans_eq (Finset.sum_congr rfl fun n _ =>
    (h _ (st.flags X (.one n) ∘ Fin.castSucc) _ _ (fun k q => ?_) fun _ _ own other => other.2 own).symm)
  show _ ↔ st.usesPreKey X n k q ∨ (∃ s, st.usesPreKey X s k q) ∧ ¬ st.usesPreKey X n k q
  grind

end Watches

/-- One can add any strings to the keys by changing the final hash at the pre-keys. -/
theorem exists_key_change (hL : L.IsSpecified) (st : L.params.Stage S)
    (distinct : Injective fun s => saltOf (st.challenge s))
    (δ : Fin S → Bits (Fin L.params.keyLength)) : ∃ Δ : L.params.Hash, ∀ final,
      (∀ s, X.derive (Δ + final) st.pk (st.preKey s) (st.challenge s) =
        δ s + X.derive final st.pk (st.preKey s) (st.challenge s)) ∧
      ∀ k q, (¬ ∃ s, st.usesPreKey X s k q) → st.oracles X final k q = st.oracles X (Δ + final) k q := by
  obtain ⟨input, derive, fields⟩ : ∃ input : Seed → L.params.Ciphertext → Bits L.params.HashInput,
      (∀ H K ct, X.derive H st.pk K ct = slice (bitAt (H (input K ct))) 0) ∧
      ∀ K ct, useOf (input K ct) = 20 ∧ seedOf (input K ct) = K ∧ pointOf (input K ct) ∘ inl = saltOf ct :=
    ⟨fun K ct => let d := bitAt (X.digest.eval (X.pkh.eval st.pk ⧺ ct))
      hashInput 20 (toNumber (fun i => d (L.params.m + 256 + i)) 56) K (slice d L.params.m)
        (saltOf ct ⧺ slice d 0), fun _ _ _ => rfl, fun _ _ => ⟨useOf_hashInput, rfl, rfl⟩⟩
  let place s := input (st.preKey s) (st.challenge s)
  have inj : Injective place := fun s t h => distinct (by
    simpa only [place, fields] using congrArg (pointOf · ∘ inl) h)
  let Δ : L.params.Hash := extend place (fun s => slice (bitAt (δ s)) 0) 0
  have outside (q) (h : ¬ ∃ s, useOf q = 20 ∧ seedOf q = st.preKey s) : Δ q = 0 :=
    extend_outside _ _ fun s same => h ⟨s, same ▸ ⟨(fields _ _).1, (fields _ _).2.1⟩⟩
  refine ⟨Δ, fun final => ⟨fun s => funext fun i => ?_, fun k q h => ?_⟩⟩
  · have short : i.1 < 1088 := i.2.trans (by rcases hL with rfl | rfl | rfl <;> decide)
    have : Δ (input (st.preKey s) (st.challenge s)) = _ := inj.extend_apply _ _ s
    simp [derive, this, slice, bitAt_of_lt _ short]
  · cases k with
    | hash => simp only [Stage.oracles, Pi.add_apply, outside q h, zero_add]
    | decaps =>
      have := outside (input ((st.accepted X q).getD st.ζ) (X.relabel st.pk q))
        fun ⟨s, _, same⟩ => h ⟨s, (fields _ _).2.1.symm.trans same⟩
      simp only [Stage.oracles, derive, Pi.add_apply, this, zero_add]

/-- A stage with real and with uniform keys is a random pair of oracles. -/
theorem exists_pairs_on_stage (hL : L.IsSpecified) (st : L.params.Stage S)
    (distinct : Injective fun s => saltOf (st.challenge s)) :
    ∃ μ : Law (Pair L.queries (L.params.Challenge S)), ∀ E : L.Attacker S,
      |play X (attacking E) .nothing true st - play X (attacking E) .nothing false st| ≤
        μ.ex (Pair.advantage E) ∧
      ∀ D z, Watches D E z → μ.ex (Pair.detection E z) =
        (play X (detecting D) .all true st + play X (detecting D) .all false st) / 2 := by
  choose Δ change using exists_key_change X hL st distinct
  let keys final s := X.derive final st.pk (st.preKey s) (st.challenge s)
  have uniform (f : L.Observer S) (focus) : play X f focus false st =
      (unif _).ex fun final => (unif _).ex fun δ =>
        f (st.oracles X (Δ δ + final)) (st.flags X focus) (st.input X (keys final)) := by
    have back (δ final) : keys final = keys (Δ δ + final) + δ := funext fun s => by
      simp only [keys, Pi.add_apply, (change δ final).1]
      rw [add_right_comm, ZModModule.add_self, zero_add]
    let g (final key) := f (st.oracles X final) (st.flags X focus) (st.input X key)
    calc _ = (unif _).ex fun final => (unif _).ex fun δ => g final (keys final + δ) :=
          Law.ex_congr _ fun final => congrArg (·.ex (g final)) (law_add_left (keys final)).symm
      _ = (unif _).ex fun δ => (unif _).ex fun final => g (Δ δ + final) (keys (Δ δ + final) + δ) :=
          (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun δ =>
            congrArg (·.ex fun final => g final (keys final + δ)) (law_add_left (Δ δ)).symm)
      _ = _ := by simp only [← back]; exact Law.ex_comm _ _ _
  refine ⟨(unif _).bind fun final => (unif _).map fun δ =>
    ⟨st.input X (keys final), _, _, _, (change δ final).2⟩, fun E => ⟨?_, fun D z watches => ?_⟩⟩ <;>
    simp only [uniform, Law.ex_bind, Law.ex_map]
  · exact Law.abs_ex_sub_le _ fun final => Law.abs_ex_sub_le _ fun δ => by
      simp only [attacking, ite_true, Pair.advantage, keys, le_refl]
  · simp only [play, watches.all, ite_true, Pair.detection, Law.ex_div_const, Law.ex_add, keys]

/-- **From the advantage to an event.** A game is a random pair of oracles, unless two salts collide. If no
detector that watches a program accepts with probability above `p`, then the program is rarely caught. -/
theorem IsGame.exists_pairs {G : (L.params.Stage S → ℝ) → ℝ} (game : IsGame G) (hL : L.IsSpecified) :
    ∃ μ : Law (Pair L.queries (L.params.Challenge S)), ∀ E : L.Attacker S,
      |G (play X (attacking E) .nothing true) - G (play X (attacking E) .nothing false)| ≤
        μ.ex (Pair.advantage E) + S ^ 2 / 2 ^ 256 ∧
      ∀ r p, E.Within r → (∀ (D : L.Detector S) z real, 0 ≤ z ∧ z ≤ 1 → D.Within r.watched → Watches D E z →
        G (play X (detecting D) .all real) ≤ p) → RarelyCaught E μ p := by
  obtain ⟨⟨stages, mean⟩, salts⟩ := game
  let win (E : L.Attacker S) real (o : Option (L.params.Stage S)) :=
    o.elim 0 (play X (attacking E) .nothing real)
  let hit (D : L.Detector S) real (o : Option (L.params.Stage S)) :=
    o.elim 0 (play X (detecting D) .all real)
  have each (o) : ∃ μ : Law (Pair L.queries (L.params.Challenge S)), ∀ E,
      |win E true o - win E false o| ≤ μ.ex (Pair.advantage E) + o.elim 0 saltsCollide ∧
      ∀ D z, Watches D E z → μ.ex (Pair.detection E z) ≤ (hit D true o + hit D false o) / 2 := by
    let idle : Pair L.queries (L.params.Challenge S) := ⟨0, fun _ _ => 0, _, noQuery, fun _ _ _ => rfl⟩
    have nothing (E : L.Attacker S) : idle.advantage E = 0 ∧ ∀ z, idle.detection E z = 0 := by
      simp [Pair.advantage, Pair.detection, idle, caught_noQuery]
    rcases o with _ | st
    · exact ⟨.pure idle, fun E => by simp [win, hit, nothing]⟩
    rw [Option.elim, saltsCollide]
    split_ifs with distinct
    · obtain ⟨μ, h⟩ := exists_pairs_on_stage X hL st distinct
      exact ⟨μ, fun E => ⟨(h E).1.trans (add_zero _).ge, fun D z watches => ((h E).2 D z watches).le⟩⟩
    have range (E real) : 0 ≤ win E real (some st) ∧ win E real (some st) ≤ 1 :=
      ⟨Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => E.accepts_nonneg _ _,
        Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => E.accepts_le_one _ _⟩
    have nonneg (D real) : 0 ≤ hit D real (some st) :=
      Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => D.accepts_nonneg _ _
    refine ⟨.pure idle, fun E => ?_⟩
    simp only [Law.ex_pure, nothing]
    exact ⟨abs_le.2 ⟨by linarith [range E true, range E false], by linarith [range E true, range E false]⟩,
      fun D _ _ => by linarith [nonneg D true, nonneg D false]⟩
  choose pairs spec using each
  refine ⟨stages.bind pairs, fun E => ⟨?_, fun r p within rare z hz => ?_⟩⟩
  · have average := stages.abs_ex_sub_le fun o => (spec o E).1
    simp only [Law.ex_add, win, ← mean] at average
    exact average.trans (add_le_add le_rfl salts)
  · obtain ⟨D, cheap, watches⟩ := exists_detector hL.ordinary within hz
    have average := stages.ex_mono fun o => (spec o E).2 D z watches
    simp only [Law.ex_div_const, Law.ex_add, hit, ← mean] at average
    exact average.trans (by linarith [rare D z true hz cheap watches, rare D z false hz cheap watches])

end ShannonKEM.KEM
