import Seal.Steps
/-! The mixing, depth, site and layer steps as one protocol on a table of bits. -/
open Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace Seal
open PolyMultLevels
abbrev F2 := ZMod 2
variable {F F' : Type} [Field F] [Fintype F] [Algebra F2 F] [Field F'] [Fintype F'] [Algebra F2 F'] {N : Type} [Fintype N] {l : ℕ}
variable (F) in
def up (x : N → F2) (n : N) : F := algebraMap F2 F (x n)
/-- A point and a form on bits, mapped to another field. -/
noncomputable def move (ι : F ≃+* F') (s : (Fin l → F) × Dual F (N → F)) : (Fin l → F') × Dual F' (N → F') :=
  (fun b => ι (s.1 b), ∑ n, ι (s.2 (Pi.single n 1)) • LinearMap.proj n)
theorem form_eq [DecidableEq N] (φ : Dual F (N → F)) (x : N → F) : φ x = ∑ n, φ (Pi.single n 1) * x n := by
  conv_lhs => rw [← univ_sum_single x, map_sum]
  exact sum_congr rfl fun n _ => by rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
theorem move_eq (ι : F ≃+* F') (s : (Fin l → F) × Dual F (N → F)) (x : Cube l → N → F2) :
    ι (s.2 (mle (fun c => up F (x c)) s.1)) = (move ι s).2 (mle (fun c => up F' (x c)) (move ι s).1) := by
  have b : ∀ a : F2, ι (algebraMap F2 F a) = algebraMap F2 F' a := fun a =>
    DFunLike.congr_fun (RingHom.ext_zmod (ι.toRingHom.comp (algebraMap F2 F)) (algebraMap F2 F')) a
  rw [form_eq]
  simp only [move, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, map_sum ι, map_mul]
  simp only [mle, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, up, b, eqw, map_prod, apply_ite ι, map_sub, map_one]
/-- Run π in the other field. -/
def via {O O' : Type} (ι : F ≃+* F') (π : F' → Proto (O' × F')) (g : O' → O) (v : F) : Proto (O × F) :=
  (π (ι v)).bind fun o => .done (g o.1, ι.symm o.2)
theorem Red.via {O O' : Type} (ι : F ≃+* F') {π : F' → Proto (O' × F')} {g : O' → O} {t t' t''} (h : Red π (ι t) t')
    (e : ∀ o, ι.symm (t' o) = t'' (g o)) : Red (via ι π g) t t'' :=
  ⟨fun _ n => (Proto.rbr_bind _ _).2 ((h.1 _ (ι.injective.ne n)).mono fun o x y => x (ι.symm.injective (y.trans (e o.1).symm))),
    (Proto.complete_bind _ _).2 (h.2.mono fun o x => (congrArg ι.symm x).trans (e o.1))⟩

variable (F) in
/-- The programs of a list after the mixing coins: units, depths (deepest first), views, public words, first weights. -/
structure Prog (N : Type) (l : ℕ) where
  U : Type
  [fU : Fintype U]
  Wi : U → Type
  n : U → ℕ
  live : ∀ u, Cube (n u) → Prop
  us : List U
  all : us.Nodup ∧ ∀ u, u ∈ us
  ds : List (Depth F fun u => Wi u → F)
  view : ∀ u, Cube (n u) → (Cube l → N → F) →ₗ[F] Wi u → F
  pub : Tb (fun u => Wi u → F) n
  s0 : Pts F n × ∀ u, Dual F (Wi u → F)
attribute [instance] Prog.fU
noncomputable def Prog.val (P : Prog F N l) (io : Cube l → N → F2) : F :=
  claim (wires P.live P.ds (base P.live P.view P.pub fun c => up F (io c))) P.s0
/-- A depth from its wires: each, expanded, is a constant, a form, and cover wires times forms. -/
noncomputable def Depth.ofWires {U : Type} {Wi Cv : U → Type} [∀ u, Fintype (Wi u)] [∀ u, Fintype (Cv u)] (k : ∀ u, Wi u → F)
    (lin : ∀ u, Wi u → Dual F (Wi u → F)) (cov : ∀ u, Cv u → Wi u) (b : ∀ u, Wi u → Cv u → Dual F (Wi u → F)) (len kc : ℕ)
    (pos : (Σ u, Cv u) ↪ Fin len) : Depth F fun u => Wi u → F where
  Cv := Cv
  gate u x w := k u w + (lin u w x + ∑ c, x (cov u c) * b u w c x)
  k u φ := φ (k u)
  lin u φ := φ ∘ₗ LinearMap.pi (lin u)
  cov u c := .proj (cov u c)
  B u φ c := φ ∘ₗ LinearMap.pi (b u · c)
  spec u φ x := by
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, ← smul_eq_mul (x _), ← map_smul φ, ← map_sum φ, ← map_add φ]
    exact congrArg φ (funext fun w => by simp)
  len := len
  kc := kc
  pos := pos
variable (F F') in
/-- A list of records with its rows, on sites that hold St bits; io gives (Out, In) less round constants from w. -/
structure Plan (St : Type) [Fintype St] (l : ℕ) where
  (E σ Mid : Type)
  [fE : Fintype E] [fσ : Fintype σ]
  (L D j e nd : ℕ)
  mix : Mix E σ L D
  row : (Cube l → St ⊕ St → F2) → ∀ x, Cube (mix.n x) → F
  prog : (σ ⊕ Fin L → F) → Prog F (St ⊕ St) l
  /-- regrouping and weighing are identities: the invariant at its start -/
  start : ∀ io c, (prog c).val io = mix.val (row io) c
  ι : F ≃+* F'
  LA : ℕ → Layer F' (Mid → F') (St ⊕ St → F') j e
  LB : ℕ → Layer F' (St ⊕ St → F') (Mid → F') j e
  io : (St → F2) → St ⊕ St → F2
  gates : ∀ w, st LA LB nd (up F' (Sum.elim w w)) = up F' (io w)
attribute [instance] Plan.fE Plan.fσ
namespace Plan
variable {St : Type} [Fintype St] (T : Plan F F' St l)
noncomputable def rest (c : T.σ ⊕ Fin T.L → F) : F → Proto (((Fin l → F) × Dual F (St ⊕ St → F)) × F) := let P := T.prog c
  seq (depths P.live P.us P.ds P.s0) fun s => seq (sites P.live P.view P.pub s) fun s =>
    via T.ι (tower T.LA T.LB T.nd (move T.ι s)) (move T.ι.symm)
/-- The mixing, depth, site and layer steps. -/
noncomputable def steps := Proto.coin (T.D / Fintype.card F) (T.σ ⊕ Fin T.L → F) fun c => T.rest c 0
def Rows (w : Cube l → St → F2) : Prop := ∀ x i, T.row (fun c => T.io (w c)) x i = 0
/-- ⟨U + U', w~(ρ)⟩ -/
noncomputable def left (w : Cube l → St → F2) (s : (Fin l → F) × Dual F (St ⊕ St → F)) : F :=
  s.2 (mle (fun c => up F (Sum.elim (w c) (w c))) s.1)
theorem red_rest (w c) : Red (T.rest c) (T.mix.val (T.row fun c => T.io (w c)) c) (left w) := by
  rw [← T.start, rest]
  refine (red_depths (T.prog c).all _ (fun _ _ h => if_neg h) _ _).seq fun s => (red_sites _ _ _ _ s).seq fun s =>
    Red.via T.ι ((red_tower T.LA T.LB (fun c => up F' (Sum.elim (w c) (w c))) T.nd (move T.ι s)).congr ?_ fun _ => rfl) fun o =>
      move_eq T.ι.symm o fun c => Sum.elim (w c) (w c)
  simp only [T.gates, move_eq]
/-- A broken row leaves a false claim on w, round by round at d/q (cross 3/q); with all rows met the honest
messages leave a true claim at all coins. -/
theorem steps_rbr (w : Cube l → St → F2) : (¬ T.Rows w → T.steps.RBR fun o => o.2 ≠ left w o.1) ∧
    (T.Rows w → T.steps.Complete fun o => o.2 = left w o.1) :=
  ⟨fun h => ⟨_, (T.mix.small _ (by simpa [Rows] using h)).trans_eq (by simp), fun c n => (T.red_rest w c).1 0 (Ne.symm n)⟩,
    fun h c => by have := (T.red_rest w c).2; rwa [show T.mix.val _ c = 0 by simp [Mix.val, mle, h _ _]] at this⟩
end Plan
end Seal
