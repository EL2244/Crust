import StatelessSigner.Statements
import Games.N000012.Served
/-! Note 000012, the stateless hash signer with random functions: Theorem B bounds EUF-CMA under the random oracle, for the quantum forgers of note 000005. -/
open Sylvanite Sylvanite.Quantum ENNReal Finset Classical HashSigs HashSigs.Par BigOperators
open HashSigs.QuantumForgery (Hs prob nq nc ncH)
set_option linter.unusedSectionVars false
noncomputable section
namespace Games.N000012.Stateless
variable {Γ Out Y κ ν β U O M Msg X Wd N : Type} {π : Par Γ (ν → β) Out Y} (e : π.Enc κ O M Msg X Wd N) (mk : List (ν → β) → Msg) [Inhabited Γ] [Inhabited β]

/-- The oracle: the hash `H`, and the function `Λ` that gives a stream for a key and an input. -/
abbrev Oracle (X Wd N κ β Out : Type) : X ⊕ (κ → β) × Wd → Type := SumR (fun _ => Out) fun _ => N → β

/-- The oracle and the seeds as a world of the note. -/
def world : (∀ q, Oracle X Wd N κ β Out q) × (U → κ → β) ≃ WL U X Wd N κ β Out where
  toFun ω := (ω.2, fun k x => ω.1 (.inr (k, x.1)) x.2, fun x => ω.1 (.inl x))
  invFun ω := (fun | .inl x => ω.2.2 x | .inr x => fun n => ω.2.1 x.1 (x.2, n), ω.1)
  left_inv ω := Prod.ext (funext fun q => by cases q <;> rfl) rfl
  right_inv _ := rfl

/-- The scheme for the keys `U`: a public key is the root with the parameter. -/
def functions (U : Type) : Functions (Oracle X Wd N κ β Out) (U → κ → β) U (Out × (κ → β)) O (U × M) ((κ → β) × (κ → β) × π.Body) where
  pub f t u := let ω := world (f, t); (e.vk mk ω u, e.P ω u)
  sign f t o m := let ω := world (f, t); π.sign (e.H mk ω.2.2) (e.H8 ω.2.2) (e.P ω m.1) (π.extS (e.S ω m.1)) (e.R ω m.1 (o, m.2)) m.2
  ok f pk m σ := π.Vf (e.H mk fun x => f (.inl x)) (e.H8 fun x => f (.inl x)) (pk m.1).1 m.2 σ

/-- Signatures verify. -/
theorem verifies (f t o m σ) (h : (functions e mk U).sign f t o m = some σ) : (functions e mk U).ok f ((functions e mk U).pub f t) m σ :=
  MainStatements.correct π _ _ _ _ _ _ _ h

variable [Nonempty Out] in
def calls : Calls (Oracle X Wd N κ β Out) U (Out × (κ → β)) O (U × M) ((κ → β) × (κ → β) × π.Body) (QL U O M X Wd (κ → β)) (π.AL κ N) where
  hash | .inl x => .H x | .inr x => .L x.1 x.2
  value | .inl _, .out o => o | .inr _, .str s => s | .inl _, _ => Classical.arbitrary _ | .inr _, _ => default
  key := .key
  pub | .key vk p => (vk, p) | _ => Classical.arbitrary _
  sign o m := .sign m.1 o m.2
  sig | .sig σ => σ | _ => none
  msg | .sign u _ m => some (u, m) | _ => none
  msg_hash q := by cases q <;> rfl
  msg_key _ := rfl
  msg_sign _ _ := rfl

theorem ncH_of_nc {Q A α} {G : QuantumForgery.Reg Q A} {ev : Q → Prop} {ev' : Hs Q A → Q → Prop} (h : ∀ θ y, ev' θ y → ev y)
    (p : QuantumForgery.Prog G α) {θ c c'} (hc : nc ev p c) (le : c ≤ c') : ncH ev' p θ c' := by
  induction p generalizing θ c c' with
  | done => trivial
  | meas _ _ _ _ ih => exact fun i => ih i (hc i) le
  | qry _ ih => exact ih hc le
  | ask y _ ih =>
    obtain ⟨c, rfl, hc⟩ := hc
    by_cases a : ev' θ y
    · rw [if_pos (h _ _ a)] at le; exact ⟨c' - 1, by rw [if_pos a]; omega, fun x => ih x (hc x) (by omega)⟩
    · exact ⟨c', by rw [if_neg a]; rfl, fun x => ih x (hc x) (by omega)⟩

variable [Finite Γ] [Fintype U] [Fintype κ] [Fintype ν] [Fintype β] [Fintype O] [Fintype M] [Fintype Msg] [Fintype Out] [Fintype Y]
  [Fintype X] [Fintype Wd] [Fintype N] [Nonempty Out] [Nonempty X]
  [DecidableEq κ] [DecidableEq β] [DecidableEq U] [DecidableEq X] [DecidableEq Wd] [DecidableEq N]

instance : ∀ q, Fintype (Oracle X Wd N κ β Out q) | .inl _ => inferInstance | .inr _ => inferInstance
instance : ∀ q, Nonempty (Oracle X Wd N κ β Out q) | .inl _ => inferInstance | .inr _ => inferInstance

variable {e mk} {μ : PMF O} {Z : Scheme _ (Oracle X Wd N κ β Out) (U × M) _ _ _} (hZ : (functions e mk U).Computes μ Z) {G : Quantum.Reg (X ⊕ (κ → β) × Wd)}
  (B : QuantumForger _ G _ (U × M) _) {q c s : ℕ} (hq : ∀ pk, (B pk).Cost (weight 1 fun _ => 0) q)
  (hc : ∀ pk, (B pk).Cost (weight 0 hashes) c) (hs : ∀ pk, (B pk).Cost (weight 0 signs) s)
include hZ hq hc hs

/-- The note's game contains EUF-CMA, with the same counts. -/
theorem contains : ∃ (G' : QuantumForgery.Reg _ _) (p : QuantumForgery.Prog G' _) (ψ : G'.St), (∀ x, (G'.pt x).isEval) ∧ ‖ψ‖ = 1 ∧ nq p q ∧
    ncH (fun η y => y.isEval ∧ ¬ e.Free mk η y) p [] c ∧
    (rom (unif _) (Z.euf (meaning B)) true).toReal ≤ 𝔼 ω : WL U X Wd N κ β Out, prob (fun _ => e.game mk ω) (e.Wins mk s ω) p [] ψ := by
  obtain ⟨p, ψ, a, b, d, le⟩ := N000012.contains (C := calls) hZ world (g := e.game mk) (fun _ => ⟨fun q => by cases q <;> rfl, fun _ => rfl, fun _ _ => rfl⟩)
    (default, default, ⟨default, default, default, default, default⟩) QL.isEval (fun _ => id) (fun _ _ => id) (fun o => (o.1.1, o.1.2, o.2)) (e.Wins mk s) (fun ω o θ ok fresh few made _ =>
      ⟨ok, fun ⟨_, h⟩ => (by rcases made _ h with ⟨_ | _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h),
        fun _ ⟨_, h⟩ => fresh (List.mem_filterMap.2 ⟨_, h, rfl⟩), fun u => (ncard_le θ (fun y : O × M => QL.sign u y.1 y.2)
          (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl) fun _ => rfl).trans few⟩) B hq hc hs
  exact ⟨_, p, ψ, fun _ => (fun y => by cases y <;> trivial : ∀ y, QL.isEval ((calls (π := π) (U := U) (O := O) (M := M) (X := X) (Wd := Wd) (N := N) (κ := κ)).hash y)) _, a, b,
    ncH_of_nc (fun _ _ h => h.1) p d le_rfl, le⟩

/-- Theorem B, for `q` quantum queries, `c` classical ones and `s` signatures. -/
theorem bound (hf : π.Fit mk) : √(rom (unif _) (Z.euf (meaning B)) true).toReal ≤
    2 * q * (√(eps1 U (κ → β) (κ → β) O (κ → β)) + √(π.eps2 U s)) +
      √((c + π.nVf : ℕ) * (eps1 U (κ → β) (κ → β) O (κ → β) + π.eps2 U s) + phi Out U (κ → β) (κ → β) (κ → β)) := by
  obtain ⟨G', p, ψ, a, b, d, f, le⟩ := contains hZ B hq hc hs
  exact (Real.sqrt_le_sqrt le).trans (by convert rand_fn_bound_whole e mk hf G' p ψ q c s a b d f)

omit hZ hq hc hs
open ConcreteParams in
/-- At the note's parameters, for up to `2 ^ 30` keys and `2 ^ 64` signatures: 62.49 bits for quantum queries and 126.99 for classical ones. -/
theorem bits (id : By 32) (path : Word) (hU : crd U ≤ 2 ^ 30) {μ Z} (hZ : (functions (encB id path) ConcreteParams.mk U).Computes μ Z) {G}
    (B : QuantumForger _ G _ (U × By 32) _) {q c : ℕ} (hq : ∀ pk, (B pk).Cost (weight 1 fun _ => 0) q)
    (hc : ∀ pk, (B pk).Cost (weight 0 hashes) c) (hs : ∀ pk, (B pk).Cost (weight 0 signs) (2 ^ 64)) :
    √(rom (unif _) (Z.euf (meaning B)) true).toReal ≤ q * (2 : ℝ) ^ (-62.49 : ℝ) + √((c + 1161) * (2 : ℝ) ^ (-126.99 : ℝ)) := by
  have : Nonempty (By 32 × Wds 121) := ⟨(encB id path).eH (.inr default)⟩
  obtain ⟨G', p, ψ, a, b, d, f, le⟩ := contains hZ B hq hc hs
  have same {Ω} (i j : Fintype Ω) (v : Ω → ℝ) : (@univ Ω i).expect v = (@univ Ω j).expect v := by rw [Subsingleton.elim i j]
  have main := rand_fn_bound_bits id path U hU G' p ψ q c a b d f
  generalize ENNReal.toReal _ = r at le ⊢
  refine le_trans (Real.sqrt_le_sqrt (le.trans_eq ?_)) main
  exact same _ _ _

end Games.N000012.Stateless
