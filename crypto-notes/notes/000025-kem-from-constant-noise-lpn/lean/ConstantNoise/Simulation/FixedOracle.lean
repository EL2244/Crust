import ConstantNoise.Simulation.LazySampling

/-!
# The whole simulation, with the oracle drawn in advance

The program for the simulation has to sample its oracle lazily. All later arguments use the form that is derived here, in
which the simulation programs a uniform oracle and then runs the attacker on it.
-/

noncomputable section
namespace ConstantNoise
open Function Parameters
variable {μ : Law Hash} {B U c : ℕ}

/-- Set the oracle so that these rows come from the seeds of the keys, and these public strings from the strings σ. -/
def Hash.withPublic {I : Type} [Finite I] (H : Hash) (seedA : Fin U → Str 256) (rows : Fin U × Fin n → Str k × Str 320)
    (σ : I → Str 256) (ω : I → PublicString) : Hash :=
  H |>.program (fun p : I × Fin 25816 => .offset (σ p.1) p.2) (fun p => (ω p.1).2 p.2)
    |>.program (fun p : I × Fin 1040 => .band (σ p.1) p.2) (fun p => (ω p.1).1 p.2)
    |>.program (fun p => .row (seedA p.1) p.2) rows

/-- The outcome of a run of the attacker. -/
def outcomes (A : Attacker U) (H : Hash) (pk : Fin U → PublicKey) (setup : Setup U c) (salt : Fin U × Fin c → Salt) :
    Law (Outcome U c) :=
  ((A pk).queries (simulatedAnswer H setup)).map fun history => ⟨setup.hash, salt, booksAfter H setup.matrixOf history⟩

/-- The simulation after it has drawn the public strings and the compressed strings. A compressed string may be missing
here, so that the same definition serves for Compress, which can abort. -/
def simulateWith (A : Attacker U) (H : Hash) (M : Fin U → KeyMatrix) (seedA : Fin U → Str 256)
    (padding : Fin U × Fin n → Str 320) (header : Fin U × Fin c → Header)
    (sent : Fin U × Fin c → PublicString × Option Compressed) : Law (Outcome U c) :=
  outcomes A (H.withPublic seedA (fun p => (front (M p.1) p.2, padding p)) (fun t => (header t).σ) fun t => (sent t).1)
    (fun ν => (label, seedA ν, back (M ν)))
    ⟨fun ν => keyHash H (label, seedA ν, back (M ν)), M, fun t => (sent t).2.map (header t).attach⟩ fun t => (header t).salt

/-- The simulation has the same outcome if the oracle is drawn in advance. -/
theorem IsRandom.ex_simulate (random : IsRandom μ B) {A : Attacker U} (fits : ∀ pk, (A pk).AsksOnly (Query.Fits B))
    (M : Fin U → KeyMatrix) (Z : Fin U × Fin c → Body) (m : Fin U × Fin c → Message) (φ : Outcome U c → ℝ) :
    (simulate A M Z m).ex φ =
      (unif _).ex fun seedA => (unif _).ex fun padding => (unif _).ex fun header : Fin U × Fin c → Header => μ.ex fun H =>
        (Law.pi fun t => sim (Z t + codeword (innerCode H (header t).r₀) (m t))).ex fun sent =>
          (simulateWith A H M seedA padding header fun t => ((sent t).1, some (sent t).2)).ex φ := by
  -- The run of the attacker, from any table.
  have run (pk hash challenge salt) (table : HashTable) :
      (((A pk).runWith (handle ⟨hash, M, challenge⟩) (table, Books.empty)).ex fun s => φ ⟨hash, salt, s.2⟩) =
        μ.ex fun H => (outcomes A (table.overlay H) pk ⟨hash, M, challenge⟩ salt).ex φ := by
    obtain ⟨eager, acts, same⟩ := random.lazy_run (c := c) ⟨hash, M, challenge⟩ (fits pk) [] .empty
    have start (H) := same H rfl
    simpa only [Law.ex_const, start, outcomes, Strategy.queries, Law.ex_map] using acts table fun _ b => φ ⟨hash, salt, b⟩
  have programmed (table : HashTable) (H seedA) (rows : Fin U × Fin n → Str k × Str 320) (σ : Fin U × Fin c → Str 256)
      (ω : Fin U × Fin c → PublicString) :
      (table |>.program (fun p : _ × Fin 25816 => .offset (σ p.1) p.2) (fun p => (ω p.1).2 p.2)
        |>.program (fun p : _ × Fin 1040 => .band (σ p.1) p.2) (fun p => (ω p.1).1 p.2)
        |>.program (fun p => .row (seedA p.1) p.2) rows).overlay H = (table.overlay H).withPublic seedA rows σ ω := by
    iterate 3 rw [HashTable.program_overlay _ _ _ _ (by simp [Use.shake, Shake.blockLength, k_eq])]
    rfl
  simp only [simulate, Law.ex_bind, Law.ex_map, run]
  refine Law.ex_congr _ fun seedA => Law.ex_congr _ fun padding => Law.ex_congr _ fun header => ?_
  -- What remains lazy are the hashes of the keys and the inner codes.
  let rest (hash : Fin U → Str 256) (H : Hash) (codes : Fin U × Fin c → CodeBlocks) : ℝ :=
    (Law.pi fun t => sim (Z t + codeword (innerCodeOf (codes t)) (m t))).ex fun sent =>
      (outcomes A (H.withPublic seedA (fun p => (front (M p.1) p.2, padding p)) (fun t => (header t).σ) fun t => (sent t).1)
        (fun ν => (label, seedA ν, back (M ν))) ⟨hash, M, fun t => some ((header t).attach (sent t).2)⟩
        fun t => (header t).salt).ex φ
  have hashes := Reveals.each fun ν =>
    random.lazy_get (β := Str 256) (.key (label, seedA ν, back (M ν))) (by simp [Use.shake, Shake.blockLength])
  have codes := Reveals.each fun t => random.lazy_code (header t).r₀
  refine Eq.trans (Law.ex_congr _ fun r => ?_) ((hashes (fun _ => none) fun H hash =>
    rest hash H fun t p => H.get (.code (header t).r₀ p.1 p.2)).trans ?_)
  · refine Eq.trans (Law.ex_congr _ fun r' => ?_) (codes r.1 (rest r.2))
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun H => Law.ex_congr _ fun sent => ?_
    rw [← programmed]
  · have blank (H) : HashTable.overlay (fun _ => none) H = H := rfl
    simp only [Law.ex_pure, blank, rest, simulateWith, innerCode_eq, keyHash_eq, Option.map_some]

end ConstantNoise
