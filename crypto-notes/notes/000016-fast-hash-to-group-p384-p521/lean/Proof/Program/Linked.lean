import Proof.Program.PortableLinked
/-! # The contracts can be met

The portable texts have a meaning in which the field routines and the runs are their C and the symbol is its model. The texts
for lanes have one in which runs repeat that squaring on two elements one after the other. -/
namespace HashToGroup.Program
open Standards Sp800186 HashToGroup.Code Isa NistP.Word Isa.Word
open NistP.Shell (val sub word length_sub)

theorem lookup_of_nodup {β : Type} {l : List (ℕ × β)} (h : (l.map (·.1)).Nodup) {e} (he : e ∈ l) :
    l.lookup e.1 = some e.2 := by
  obtain ⟨b, q⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨e, he, beq_self_eq_true _⟩)
  rw [q, ← eq_of_nodup h (mem_of_lookup q) he rfl]

theorem meaning : ∃ G, Implements G Field.code :=
  ⟨_, close_implements ⟨fun _ => id, fun _ _ => True⟩ _ (by decide +kernel)⟩

abbrev Routines := List (String × (List W → List W))

/-- The routines have distinct numbers, which a well-formed table leaves open. -/
def Apart (B : Build) (lib own : List String) : Prop :=
  let l := lib.map (fun f => B.names.idxOf s!"fastp{B.curve}_{f}_{B.suffix}") ++ own.map fun f => B.names.idxOf s!"p{B.curve}_{f}"
  wfTable 0 B.code ∧ l.Nodup ∧ ∀ i ∈ l, B.code[i]?.join.isNone

instance (B l o) : Decidable (Apart B l o) := by unfold Apart; infer_instance

theorem exists_linking (B : Build) (G : Calls) (ids : List (String × ℕ)) (own : Routines)
    (A : Apart B (ids.map (·.1)) (own.map (·.1))) :
    ∃ F, Implements F B.code ∧ Takes B F G ids ∧ ∀ e ∈ own, B.own F e.1 = e.2 := by
  let l := ids.map (fun e => (B.names.idxOf s!"fastp{B.curve}_{e.1}_{B.suffix}", G.fn e.2)) ++
    own.map fun e => (B.names.idxOf s!"p{B.curve}_{e.1}", e.2)
  replace A : wfTable 0 B.code ∧ (l.map (·.1)).Nodup ∧ ∀ i ∈ l.map (·.1), B.code[i]?.join.isNone := by
    simpa only [Apart, l, List.map_append, List.map_map, Function.comp_def] using A
  have is : ∀ e ∈ l, (close ⟨fun i => (l.lookup i).getD id, fun _ _ => True⟩ 0 B.code).fn e.1 = e.2 := fun e he =>
    (close_open _ _ _ fun f q => by simpa [q] using A.2.2 _ (List.mem_map_of_mem he)).1.trans
      (congrArg (·.getD id) (lookup_of_nodup A.2.1 he))
  exact ⟨_, close_implements _ _ A.1, fun e he => is _ (List.mem_append_left _ (List.mem_map_of_mem he)),
    fun e he => is _ (List.mem_append_right _ (List.mem_map_of_mem he))⟩

def symbols (B : Build) (S : Symbol.Field) : Routines :=
  [("is_square", fun x => [Symbol.isSquare (B.at x 0) S]),
   ("is_square2", fun x => [Symbol.isSquare (B.at x 0) S, Symbol.isSquare (B.at x 1) S]),
   ("invert_is_square", fun x => (Symbol.invertIsSquare (B.at x 0) S).2 ++ [(Symbol.invertIsSquare (B.at x 0) S).1])]

def runs := ["run_sqr", "pair_load", "pair_store", "pair_mul", "pair_run_sqr"]

variable {p : ℕ} [NeZero p] {B : Build} {F G : Calls} {ids : List (String × ℕ)} {S : Symbol.Field}

theorem models {l : Routines} (h : ∀ e ∈ symbols B S ++ l, B.own F e.1 = e.2) : Models B F S := fun x => by
  simp only [symbols, List.cons_append, List.forall_mem_cons] at h
  exact ⟨congrFun h.1 x, congrFun h.2.1 x, congrFun h.2.2.1 x⟩

/-- Runs in terms of routines `lib` on n words, for pairs of k words. -/
def ideal (n k : ℕ) (lib : String → List W → List W) (tight : List W → List W) : Routines :=
  [("run_sqr", fun x => (lib "fe_sqr")^[(word x n).toNat] (sub x 0 n)),
   ("pair_load", fun x => tight (sub x 0 n) ++ tight (sub x n n)),
   ("pair_store", id),
   ("pair_mul", fun x => lib "fe_mul" (sub x 0 n ++ sub x k n) ++ lib "fe_mul" (sub x n n ++ sub x (k + n) n)),
   ("pair_run_sqr", fun x => (lib "fe_sqr")^[(word x k).toNat] (sub x 0 n) ++ (lib "fe_sqr")^[(word x k).toNat] (sub x n n))]

theorem linked (fits : Fits B p) (hp : B.n + B.n ≤ B.pair)
    (A : Apart B (ids.map (·.1)) (["is_square", "is_square2", "invert_is_square"] ++ runs))
    (names : ∀ f ∈ ["fe_sqr", "fe_mul", "fe_from_words", if B.radix = 64 then "fe_tighten" else "fe_to_words"],
      (ids.lookup f).isSome)
    (library : ∀ F, Takes B F G ids → Library B F p) (D : Decides p B.n S) : ∃ F, Linked B F p := by
  let lib := fun f x => sub (G.fn ((ids.lookup f).getD 0) x) 0 B.n
  obtain ⟨F, I, T, O⟩ := exists_linking B G ids (symbols B S ++ ideal B.n B.pair lib fun a =>
    lib "fe_from_words" (lib (if B.radix = 64 then "fe_tighten" else "fe_to_words") a)) A
  have Lb := library F T
  have L : ∀ f, (ids.lookup f).isSome → lib f = call1 B F f := fun f h => by
    obtain ⟨i, h⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 h
    funext x
    simp only [lib, call1, T (f, i) (by simp [e]), h, Option.getD_some]
  have M := models O
  simp only [symbols, ideal, List.cons_append, List.nil_append, List.forall_mem_cons] at O names
  rw [L _ names.1, L _ names.2.1, L _ names.2.2.1, L _ names.2.2.2.1] at O
  obtain ⟨-, -, -, o1, o2, o3, o4, o5, -⟩ := O
  have len : ∀ f x, (call1 B F f x).length = B.n := fun _ _ => length_sub ..
  have run := fun x k => (both_iterate (len "fe_sqr") x k).2
  refine ⟨F, I, Lb, symbols_of M D, _, runs_of_library fits Lb hp (tight := fun a => call1 B F "fe_from_words" (canon B F a))
    ?_ fun a h l => ⟨?_, len ..⟩⟩
  · constructor <;> intros <;> simp only [o1, o2, o3, o4, o5, id] <;> apply Program.sub_self <;> simp [run, len]
  · call c := Lb.to_words a
    rw [Program.sub_self l] at c
    exact from_num Lb fits (c h)

theorem closed384 : ∃ F, Portable384 F := by
  obtain ⟨G, I⟩ := meaning
  obtain ⟨H, IH, U, -⟩ := exists_linking R384 G inRuns384 [] (by decide +kernel)
  obtain ⟨F, IF, T, O⟩ := exists_linking B384 G portable384 (symbols B384 Symbol.P384 ++ runs.map fun f => (f, R384.own H f))
    (by simp only [symbols, List.map_append, List.map_map, List.map_cons, List.map_nil, runs]; decide +kernel)
  exact ⟨F, IF, models O, G, H, I, IH, T, U, fun f hf => O _ (List.mem_append_right _ (List.mem_map_of_mem hf))⟩

theorem lanes384 : ∃ F, Linked B384Lanes F P384.p := by
  obtain ⟨G, I⟩ := meaning
  exact linked (B := B384Lanes) (ids := portable384) (W384.fits B384Lanes) (by decide) (by decide +kernel) (by decide +kernel)
    (fun _ => library384 (B := B384Lanes) I) Claim.symbol_384

theorem linked384 : ∀ B ∈ [B384, B384Lanes], ∃ F, Linked B F P384.p := by
  simp only [List.forall_mem_cons]
  exact ⟨closed384.imp fun _ => portable_linked384, lanes384, nofun⟩

theorem closed521 : ∃ F, Portable521 F := by
  obtain ⟨G, I⟩ := meaning
  obtain ⟨H, IH, U, -⟩ := exists_linking R521 G inRuns521 [] (by decide +kernel)
  obtain ⟨F, IF, T, O⟩ := exists_linking B521 G portable521 (symbols B521 Symbol.P521 ++ runs.map fun f => (f, R521.own H f))
    (by simp only [symbols, List.map_append, List.map_map, List.map_cons, List.map_nil, runs]; decide +kernel)
  exact ⟨F, IF, models O, G, H, I, IH, T, U, fun f hf => O _ (List.mem_append_right _ (List.mem_map_of_mem hf))⟩

theorem lanes521 : ∃ F, Linked B521Lanes F P521.p := by
  obtain ⟨G, I⟩ := meaning
  exact linked (B := B521Lanes) (ids := portable521) (W521.fits B521Lanes) (by decide) (by decide +kernel) (by decide +kernel)
    (fun _ => library521 (B := B521Lanes) I) Claim.symbol_521

theorem linked521 : ∀ B ∈ [B521, B521Lanes], ∃ F, Linked B F P521.p := by
  simp only [List.forall_mem_cons]
  exact ⟨closed521.imp fun _ => portable_linked521, lanes521, nofun⟩

end HashToGroup.Program
