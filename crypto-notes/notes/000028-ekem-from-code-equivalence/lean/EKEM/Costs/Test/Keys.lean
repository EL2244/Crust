import EKEM.Costs.Hashing
import EKEM.Costs.Routines
import EKEM.ChosenCiphertexts.Runs
import EKEM.Scheme.Graph

/-! # Step 6: the table of keys

The reduction generates the keys once, and keeps for each of them what it needs to answer queries. -/

noncomputable section
namespace EKEM
open Complexity Matrix
set_option synthInstance.maxSize 2048

variable {X β : Type} [Bits β] {Γ : Access X} {S : Set (X → F2)} {O : X → Hash} {a t : ℕ}

theorem Computes.promise {v : X → β} {p : β → Prop} (h : Computes Γ S v t) (hp : ∀ x, p (v x)) :
    Computes Γ S (fun x => (⟨v x, hp x⟩ : Subtype p)) t :=
  h.same fun _ h => h

theorem ofFn_bits {x : List Bool} (h : x.length = a) : List.ofFn (fun i : Fin a => padded x i) = x :=
  first_eq_ofFn.symm.trans (first_padded h)

theorem Computes.writes (f : X → List Bool) (h : Computes Γ S (fun x (i : Fin a) => padded (f x) i) t)
    (length : ∀ x, (f x).length = a) : Writes Γ S f a t :=
  ⟨_, h, fun x => ofFn_bits (length x)⟩

namespace Test

abbrev Skew : Type := {M : FirstCode // M.1ᵀ = -M.1}
abbrev DualRows : Type := {g : Rows // IsSelfDual (rowSpan g)}
abbrev ValidKey : Type := {pk : PublicKey // pk.Valid}

/-- A public key, with the two codes from which its challenges are computed. -/
abbrev Key : Type := ValidKey × DualRows × DualRows

def source (key : Key) : Source := ⟨key.1.1, rowSpan key.2.1.1, rowSpan key.2.2.1⟩

theorem len_dualRows : len DualRows = 9514 * (19029 * 6) := by
  simp only [len_subtype, len_fun, len_prod, len_F, Fintype.card_fin, R_eq, n_eq]
  rw [w_eq]

theorem len_firstCode : len FirstCode ≤ 2 ^ 30 := by
  simp only [len_matrix, len_fun, len_prod, len_F, Fintype.card_fin, R_eq]
  omega

theorem len_publicKey_le : len PublicKey ≤ 2 ^ 30 := by
  change len ((Fin 512 → Bool) × (Fin R → Prop) × FirstCode) ≤ _
  simp only [len_matrix, len_fun, len_prod, len_F, len_bool, len_prop, Fintype.card_fin, R_eq]
  omega

/-! ## The two codes of a key -/

def rows (M : Skew) : DualRows :=
  ⟨straight_graph.choose M.1, (straight_graph.choose_spec.2 M.1).symm ▸ isSelfDual_graph M.2 _⟩

theorem span_rows (M : Skew) : rowSpan (rows M).1 = graph M.1.1 M.1.2 := straight_graph.choose_spec.2 M.1

theorem straight_rows : Straight rows (2 ^ 40) :=
  ((straight_graph.choose_spec.1.comp (.free fun M : Skew => M.1)).subtype fun M => (rows M).2).mono (by omega)

def secondCode (pk : ValidKey) : Skew := ⟨(pk.1.T, pk.1.t), pk.2.skew⟩

theorem straight_secondCode : Straight secondCode 0 :=
  (Straight.free fun pk : ValidKey => (pk.1.T, pk.1.t)).subtype (p := fun M => M.1ᵀ = -M.1) (·.2.skew)

/-- Whether the seed expands, and to what. -/
def firstCode (H : Hash) (seed : List Bool) : Bool × Skew :=
  ((readMatrix (H (header 9 seed))).isSome, ⟨(readMatrix (H (header 9 seed))).getD 0, by
    cases eq : readMatrix (H (header 9 seed))
    exacts [by simp, (solution_spec eq).1.1]⟩)

theorem expand_eq (H : Hash) (seed : List Bool) :
    expand H seed = if (firstCode H seed).1 then some (rowSpan (rows (firstCode H seed).2).1) else none := by
  rw [span_rows]
  cases eq : readMatrix (H (header 9 seed)) <;> simp [expand, firstCode, eq]

theorem computes_firstCode (mode : Γ.mode = .classical) (asks : Asks Γ S O) {seed : X → List Bool}
    (h : Writes Γ S seed a 0) : Computes Γ S (fun x => firstCode (O x) (seed x)) (76 * 2 ^ 36) := by
  obtain ⟨g, hg, eq⟩ := straight_readMatrix
  have read := ((asks S le_rfl _ 1024 (by omega) (16 * samples) (by norm_num [samples_def])
      (h.header 9)).straight hg).congr fun _ => eq _
  have both := read.share fun _ _ read => (read.free fun o => o.isSome).pair
    ((read.straight (straight_getD 0)).promise (p := fun M : FirstCode => M.1ᵀ = -M.1) fun x =>
      (firstCode (O x) (seed x)).2.2)
  refine both.mono ?_
  grw [len_firstCode]
  add_up [samples_def]

/-! ## An entry of the table -/

/-- The long identifier; whether the seed expands, and the two codes of the key; the two codes for challenges. -/
abbrev Entry : Type := (Fin 512 → Bool) × (Bool × DualRows × DualRows) × DualRows × DualRows

theorem len_entry : len Entry ≤ 2 ^ 33 := by
  simp only [len_prod, len_dualRows, len_fun, len_bool, Fintype.card_fin]
  omega

def entry (H : Hash) (key : Key) : Entry :=
  (fun i => padded (longId H key.1.1) i,
    ((firstCode H key.1.1.seed).1, rows (firstCode H key.1.1.seed).2, rows (secondCode key.1)), key.2)

theorem encrypt_eq (H : Hash) (key : Key) (K : Message) : encrypt H key.1.1 K =
    if (entry H key).2.1.1 then
      ((makeSpaces (rowSpan (entry H key).2.1.2.1.1) (rowSpan (entry H key).2.1.2.2.1) (coins H key.1.1 K).1
        (coins H key.1.1 K).2 K).map Spaces.encode).map (· ++ tagOf H key.1.1 K)
    else none := by
  rw [encrypt, expand_eq, Option.map_map, Option.map_eq_bind]
  simp only [entry, span_rows (secondCode _)]
  cases (firstCode H key.1.1.seed).1 <;> rfl

irreducible_def keyLength : ℕ := 8 * 26764026

/-- The key as the attacker gets it, and its entry. -/
def stored (H : Hash) (key : Key) : (Fin keyLength → Bool) × Entry := (fun i => padded key.1.1.encode i, entry H key)

theorem computes_stored (mode : Γ.mode = .classical) (asks : Asks Γ S O) {key : X → Key} (hkey : Computes Γ S key 0)
    (code : Computes Γ S (fun x => firstCode (O x) (key x).1.1.seed) 0) :
    Computes Γ S (fun x => stored (O x) (key x)) (170 * 2 ^ 36) := by
  have codes := ((code.free (·.1)).pair (((code.free (·.2)).straight straight_rows).pair
    (((hkey.free (·.1)).straight straight_secondCode).straight straight_rows))).pair (hkey.free (·.2))
  have := ((hkey.free (·.1)).string straight_encodeKey).share fun S' sub encoded =>
    (encoded.bits keyLength).pair ((((asks.weaken sub).longId encoded (by omega)).bits 512).pair (codes.weaken sub))
  exact this.mono (by omega)

/-! ## Honest keys -/

variable (spare : ValidKey) {seed : List Bool} (length : seed.length = 512) (g : Mask n)

/-- Whether key generation succeeds on the first code `M`, and its result. A spare key stands in after an abort. -/
def honest (M : Bool × Skew) : Bool × Key :=
  let made := (makeKey seed (graph M.2.1.1 M.2.1.2) g).map (·.pk)
  let pk : ValidKey := ⟨made.getD { spare.1 with seed }, by
    cases eq : makeKey seed (graph M.2.1.1 M.2.1.2) g <;> simp only [made, eq]
    exacts [{ spare.2 with length_seed := length }, (solution_spec eq).1.pk]⟩
  (M.1 && made.isSome, pk, rows M.2, rows (secondCode pk))

theorem seed_honest (M) : (honest spare length g M).2.1.1.seed = seed := by
  cases eq : makeKey seed (graph M.2.1.1 M.2.1.2) g <;> simp only [honest, eq]
  exacts [rfl, (solution_spec eq).2.1]

theorem honestSource_eq (H : Hash) : honestSource H seed g =
    if (honest spare length g (firstCode H seed)).1 then some (source (honest spare length g (firstCode H seed)).2)
    else none := by
  rw [honestSource, expand_eq]
  obtain ⟨ok, M⟩ := firstCode H seed
  cases ok
  · rfl
  · cases eq : makeKey seed (graph M.1.1 M.1.2) g <;> simp [honest, source, span_rows, secondCode, eq]

theorem computes_honest (mode : Γ.mode = .classical) {M : X → Bool × Skew} (code : Computes Γ S M 0) :
    Computes Γ S (fun x => honest spare length g (M x)) (220 * 9514 ^ 3 + 33 * 2 ^ 36) := by
  refine (((code.free (·.2)).straight (straight_makeKey seed length g)).share (t := 33 * 2 ^ 36)
    fun S' sub made => ?_).mono (by omega)
  replace code := code.weaken sub
  have value := (made.straight (straight_getD (⟨seed, spare.1.P, spare.1.T, spare.1.t⟩ : PublicKey))).mono (t := 2 ^ 33)
    (by grw [len_publicKey_le]; omega)
  have pk : Computes Γ S' (fun x => (honest spare length g (M x)).2.1) (2 ^ 33) :=
    value.promise (p := PublicKey.Valid) fun x => (honest spare length g (M x)).2.1.2
  exact (((code.free (·.1)).and (made.free fun o => o.isSome)).pair
    (pk.pair (((code.free (·.2)).straight straight_rows).pair
    ((pk.straight straight_secondCode).straight straight_rows)))).mono (by omega)

end Test
end EKEM
