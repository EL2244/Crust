import StatelessSigner.SeedLayerGames
open Finset BigOperators Classical Function
namespace HashSigs.SeedDerive
open QuantumForgery RandomFunctionGame
variable (G : Game) {D S0 Lab Sib : Type} [Fintype S0] [Nonempty S0] [Fintype Lab] [Nonempty Lab]
  [Fintype Sib] [Nonempty Sib] {r : ℕ}
local notation "Sl" => (Lab → G.Sd) × Sib
local notation "Q'" => Qy D (Lab × G.X) (G.Y ⊕ S0)
local notation "A'" => ((G.A × Sib) ⊕ G.A ⊕ Sl) ⊕ S0
local notation "Qb" => Qy (D × Fin r) G.X G.Y
local notation "Ab" => G.A ⊕ G.Sd

noncomputable def gen (f : G.F) (m : D → S0) (rel : D → Prop) (h : S0 → Sl) (T : D → Sl) : Q' → A'
  | .use d x => .inl (.inl (G.use f ((T d).1 x.1) x.2, (T d).2))
  | .corrupt d => .inr (m d)
  | .ev (.inl y) => .inl (.inr (.inl (G.ev f y)))
  | .ev (.inr s) => .inl (.inr (.inr (ovr (fun d s => rel d ∧ m d = s) T h s)))
noncomputable def TL (T : D → Sl) (sd : D × Fin r → G.Sd) (l : D → List Lab) (d : D) : Sl :=
  (ovr (fun (i : Fin r) y => (l d)[i.1]? = some y) (fun i => sd (d, i)) (T d).1, (T d).2)
noncomputable def ansL (f : G.F) (m : D → S0) (h : S0 → Sl) (T : D → Sl) (sd : D × Fin r → G.Sd)
    (θ : Hs Q' A') (q : Q') : A' :=
  gen G f m (fun d => asked θ (.corrupt d)) h (TL G T sd fun d => stp θ d (lab θ d) q) q
theorem TL_at (T : D → Sl) (sd : D × Fin r → G.Sd) {l d} (nd : (l d).Nodup) {i : Fin r} {y}
    (h : (l d)[i.1]? = some y) : (TL G T sd l d).1 y = sd (d, i) :=
  ovr_at (Rel := fun (i : Fin r) y => (l d)[i.1]? = some y) (val := fun i => sd (d, i)) h fun _ k => Fin.ext (get_inj nd k h)

variable (R' : Reg (Qy D (Lab × G.X) (G.Y ⊕ S0)) (((G.A × Sib) ⊕ G.A ⊕ (Lab → G.Sd) × Sib) ⊕ S0))
  (m : D → S0) (h : S0 → (Lab → G.Sd) × Sib) (T : D → (Lab → G.Sd) × Sib) [Nonempty (D × Fin r)]
noncomputable def wrap (a : Ab) : A' := match a with
  | .inl a => .inl (.inr (.inl a))
  | .inr _ => .inl (.inr (.inr (h (Classical.arbitrary _))))
def wrapU (d : D) (a : Ab) : A' := match a with
  | .inl a => .inl (.inl (a, (T d).2))
  | .inr _ => .inl (.inr (.inr (T d)))
variable (r) in
noncomputable def RB : Reg Qb Ab where
  X := R'.X
  Z := R'.Z
  pt x := match R'.pt x with
    | .ev (.inl y) => .ev y
    | _ => .ev (Classical.arbitrary _)
  act x a := match R'.pt x with
    | .ev (.inl _) => R'.act x (wrap G h a)
    | _ => 1
def R2 : Reg Q' A' where
  X := R'.X
  Z := R'.Z
  pt := R'.pt
  act x a := match R'.pt x with
    | .ev (.inl _) => 1
    | _ => R'.act x a
noncomputable def askAll {R : Reg Qb Ab} {O : Type} (d : D) :
    List (Fin r) → (D × Fin r → G.Sd) → ((D × Fin r → G.Sd) → Prog R O) → Prog R O
  | [], kn, k => k kn
  | i :: l, kn, k => .ask (.corrupt (d, i)) fun a =>
      askAll d l (update kn (d, i) (a.getRight?.getD (kn (d, i)))) k
variable {R'}
theorem askAll_n {R : Reg Qb Ab} {O : Type} (d : D) (l kn) (k : _ → Prog R O) (q c) :
    ((∀ kn, nq (k kn) q) → nq (askAll G d l kn k) q) ∧
    ((∀ kn, nc Qy.isEv (k kn) c) → nc Qy.isEv (askAll G d l kn k) c) := by
  induction l generalizing kn with
  | nil => exact ⟨fun a => a _, fun a => a _⟩
  | cons i l ih => exact ⟨fun a _ => (ih _).1 a, fun a => ⟨c, by simp [Qy.isEv], fun _ => (ih _).2 a⟩⟩

variable (f : G.F) (sd : D × Fin r → G.Sd)
theorem askAll_p {R : Reg Qb Ab} {O : Type} (d : D) (l kn) (k : _ → Prog R O) (E θ ψ) :
    ∃ kn' θ', prob (fun _ => G.ans f sd) E (askAll G d l kn k) θ ψ = prob (fun _ => G.ans f sd) E (k kn') θ' ψ ∧
      (∀ u, kn u = sd u ∨ (u.1 = d ∧ u.2 ∈ l) → kn' u = sd u) ∧ (Ord θ → Ord θ') ∧
      (∀ u x, asked θ' (.use u x) ↔ asked θ (.use u x)) ∧
      ∀ u, asked θ' (.corrupt u) → u.1 = d ∨ asked θ (.corrupt u) := by
  induction l generalizing kn θ with
  | nil => exact ⟨kn, θ, rfl, by simp, id, fun _ _ => Iff.rfl, fun _ => .inr⟩
  | cons i l ih =>
    obtain ⟨kn', θ', a, b, c, e, g⟩ := ih (update kn (d, i) (sd (d, i))) ((.corrupt (d, i), .inr (sd (d, i))) :: θ)
    refine ⟨kn', θ', ?_, fun u hu => b u ?_, fun o => c (ord_cons.2 ⟨by simp, o⟩), fun u x => ?_, fun u hu => ?_⟩
    · rw [← a]; simp [prob, askAll, tot, Game.ans]
    · by_cases z : u = (d, i)
      · left; simp [z]
      · rw [update_of_ne z]
        refine hu.imp id fun w => ⟨w.1, (List.mem_cons.1 w.2).resolve_left fun v => z (Prod.ext w.1 v)⟩
    · rw [e, asked_cons]; simp
    · rcases g u hu with w | w
      · exact .inl w
      · rcases (asked_cons _ _ _).1 w with w | w
        · injection w with w; exact .inl (w ▸ rfl)
        · exact .inr w
theorem ansL_kn {η : Hs Q' A'} {kn : D × Fin r → G.Sd} (i : ∀ u, asked η (.corrupt u.1) → kn u = sd u) (f' s) :
    ansL G f' m h T kn η (.ev (.inr s)) = ansL G f m h T sd η (.ev (.inr s)) := by
  simp only [ansL, gen]; congr 3
  refine ovr_congr (fun _ => Iff.rfl) (fun d k => ?_) rfl
  simp only [TL, fun j => i (d, j) k.1]
end HashSigs.SeedDerive
