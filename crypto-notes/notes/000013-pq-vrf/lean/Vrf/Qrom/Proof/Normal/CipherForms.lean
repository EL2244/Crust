import Vrf.Qrom.Proof.Normal.Ahead
import Vrf.Qrom.Statement.Superposed
/-! # Both games on the cipher, as one family of tables -/
noncomputable section
namespace Vrf.Qrom.Normal.Cipher
open Classical Vrf.Core Function Vrf.Math
open Quantum (Code)
open Common hiding right map_bind
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {K X Seed In : Type} [Fintype K] [Fintype X] [AddCommGroup X] [Fintype Seed] [Nonempty K] [Nonempty Seed]
  (key : Seed → Bool → K) (b : K → X) (B : Finset In)

/-- The points of H under other public keys, and the inputs under the user's key. -/
abbrev Points (X Seed In : Type) := ((Seed × X × X) × In) ⊕ In
/-- H is uniform under other keys, and has the law μ outside B under the user's key. -/
def hashLaw (μ : PMF K) : Points X Seed In → PMF K := Sum.elim (fun _ => unif K) fun _ => μ
variable {B} in
/-- Where H at z is kept: in the table on B, or below. -/
def place (pk : Seed × X × X) (z : (Seed × X × X) × In) : B ⊕ Points X Seed In :=
  if z.1 = pk then if h : z.2 ∈ B then .inl ⟨z.2, h⟩ else .inr (.inr z.2) else .inr (.inl z)
variable (P : K → Equiv.Perm X) (pk : Seed × X × X) (t : B → K) (out : B → X) (v : K → X)
/-- The attacker's table: the cipher P, H equal to t on B, the outputs out, and the value v a under the cipher key a. -/
def seen (g : Points X Seed In → K) : (c : _ ⊕ (cipher key b B).Ask) → Two (Calls K X Seed In) (cipher key b B).Reply c
  | .inl (.inl c) => both (P c.1) c.2
  | .inl (.inr z) => Sum.elim t g (place pk z)
  | .inr (.output e) => some (out e)
  | .inr (.act a) => a.elim
  | .inr (.peek x) => v (g (.inr x))
/-- The same from one call below. -/
def answer : (c : _ ⊕ (cipher key b B).Ask) → Prog (Points X Seed In) (fun _ => K) (Two (Calls K X Seed In) (cipher key b B).Reply c)
  | .inl (.inl c) => pure (both (P c.1) c.2)
  | .inl (.inr z) => Sum.elim (fun e => pure (t e)) call (place pk z)
  | .inr (.output e) => pure (some (out e))
  | .inr (.act a) => a.elim
  | .inr (.peek x) => v <$> call (.inr x)
theorem fixed_answer (g) {α : Type} (p : Prog _ _ α) :
    fixed g (p.via (answer key b B P pk t out v)) = fixed (seen key b B P pk t out v g) p := fixed_via _ _ _ (by
  rintro ((c | z) | e | a | x)
  exacts [rfl, by simp only [answer, seen]; cases place pk z <;> rfl, rfl, a.elim, rfl]) p
theorem reads_answer (c) : Reads all all (answer key b B P pk t out v c) 1 := by
  rcases c with (c | z) | e | a | x
  exacts [trivial, by simp only [answer]; cases place pk z; exacts [trivial, ⟨rfl, le_rfl, fun _ => trivial⟩], trivial, a.elim,
    ⟨rfl, le_rfl, fun _ => trivial⟩]
theorem place_injective : Injective (place (B := B) pk) := fun z z' e => by
  unfold place at e
  split_ifs at e with a _ a' _ a' <;> first
    | exact Sum.inl.inj (Sum.inr.inj e)
    | (simp at e; done)
    | exact Prod.ext (by simp only [*]) (by simpa using e)
theorem place_in (e : B) : place (B := B) pk (pk, e.1) = .inl e := by simp [place]
theorem place_out (x : {x // x ∉ B}) : place (B := B) pk (pk, x) = .inr (.inr x) := by simp [place, x.2]
variable {key b B} (A : (cipher key b B).Player Prop)
/-- The law of the attacker's verdict. -/
def verdict (μ : PMF K) : PMF Prop := (Env.random (hashLaw μ)).law ((A pk).via (answer key b B P pk t out v))
variable (key b) in
/-- The public key. -/
def pub (s : Seed) (k : X) : Seed × X × X :=
  (s, P (key s false) (k + b (key s false)) + k, P (key s true) (k + b (key s true)) + k)
/-- Two constant families as one. -/
def flat {F Z Y : Type} : (c : F ⊕ Z) → Two (fun _ => Y) (fun _ => Y) c → Y | .inl _ => id | .inr _ => id

theorem real_host (k : X) (g c) : fixed (Math.join (fun x : K × Bool × X => both (P x.1) x.2) fun z => Sum.elim t g (place pk z))
    ((cipher key b B).bare.host c (pk, k)) =
      .pure (seen key b B P pk t (fun e => P (t e) k + k) (fun a => P a k + k) g c, pk, k) := by
  rcases c with (c | z) | e | a | x
  · rfl
  · rfl
  · exact congrArg (fun a => PMF.pure (some (P (Sum.elim t g a) k + k), pk, k)) (place_in B pk e)
  · exact a.elim
  · exact congrArg (fun a => PMF.pure (P (Sum.elim t g a) k + k, pk, k)) (place_out B pk x)
theorem real_run (k : X) : (Env.random fun _ => unif K).law (((A pk).serve (cipher key b B).bare.host (pk, k) >>= fun r => pure r.1).via
    (Math.fill fun x : K × Bool × X => both (P x.1) x.2)) = (unif (B → K)).bind fun t =>
      verdict P pk t (fun e => P (t e) k + k) (fun a => P a k + k) A (unif K) := by
  refine ahead (fun z => flat _) (place_injective B pk) (fun z => ?_) fun t g => ?_
  · rcases place pk z with e | z | x <;> exact PMF.map_id _
  · have e (z) : flat _ (Math.join (R := fun _ => K) (R' := fun _ => K) t g z) = Sum.elim t g z := by cases z <;> rfl
    rw [Math.fixed_fill, fixed_answer]
    simp only [e]
    exact fixed_still (real_host P pk t k g) _
theorem real_form : (beside (idealCipher K X) (.random fun _ => unif K)).law ((cipher key b B).bare.run A ()) =
    (unif _).bind fun P => (unif Seed).bind fun s => (unif X).bind fun k => (unif (B → K)).bind fun t =>
      verdict P (pub key b P s k) t (fun e => P (t e) k + k) (fun a => P a k + k) A (unif K) := by
  rw [idealCipher, law_drawn]
  refine congrArg _ (funext fun P => ?_)
  simp only [← real_run, ← Env.law_sample_seq]
  rfl
variable (key) in
/-- The cipher keys that H avoids outside B. -/
def taken (s : Seed) : Finset K := Finset.univ.image t ∪ {key s false, key s true}
/-- The points below, among the simulator's tables. -/
def spread (S : Finset K) : Points X Seed In → ((Seed × X × X) × In) ⊕ In × Finset K := Sum.map id (·, S)
theorem ideal_host (g : _ → K) (c) : fixed (Math.join (Math.join (fun x : K × Bool × X => both (P x.1) x.2) fun z => g (.inl z))
    (Math.join (Math.join v fun z => g (.inr z)) out)) (((keyless key b B).game fun _ => unif X).host c ((pk, t), [])) =
      .pure (seen key b B P pk t out v (fun z => g (spread (taken key t pk.1) z)) c, (pk, t), []) := by
  rcases c with (c | z) | e | a | x
  · rfl
  · simp only [System.Sim.game, keyless, seen, place]
    split_ifs <;> rfl
  · rfl
  · exact a.elim
  · simp only [System.Sim.game, keyless, seen, dif_neg x.2]
    rfl
theorem ideal_run (f : Prog _ (Two (fun _ => K) (Two (keyless key b B).V fun _ => X)) Prop) (hf : ∀ g, fixed g f =
    fixed (Math.join (Math.join (fun x : K × Bool × X => both (P x.1) x.2) fun z => g (.inl z)) fun z => g (.inr z))
      ((A pk).serve ((keyless key b B).game fun _ => unif X).host ((pk, t), []) >>= fun r => pure r.1)) :
    (Env.random (sides (fun _ => unif K) ((keyless key b B).game fun _ => unif X).ν)).law f = (unif (K ⊕ B → X)).bind fun y =>
      verdict P pk t (fun e => y (.inr e)) (fun a => y (.inl a)) A (Common.given (unif K) (· ∉ taken key t pk.1)) := by
  let ν : (_ ⊕ In × Finset K) → PMF K := Sum.elim (fun _ : (Seed × X × X) × In => unif K) fun z => Common.given (unif K) (· ∉ z.2)
  refine (ahead (F := K ⊕ B) (Y := X) (ν := ν)
    (e := fun | .inl z => .inr (.inl z) | .inr (.inl (.inl a)) => .inl (.inl a) | .inr (.inl (.inr z)) => .inr (.inr z)
              | .inr (.inr e) => .inl (.inr e))
    (fun | .inl _ => id | .inr (.inl (.inl _)) => id | .inr (.inl (.inr _)) => id | .inr (.inr _) => id) ?_ ?_
    (p' := fun y => ((A pk).via (answer key b B P pk t (fun e => y (.inr e)) fun a => y (.inl a))).via
      fun z => call (spread (taken key t pk.1) z)) fun y g => ?_).trans (congrArg _ (funext fun y => .symm ?_))
  · rintro (a | (a | a) | a) (c | (c | c) | c) e <;> simp_all
  · rintro (a | (a | a) | a) <;> exact PMF.map_id _
  · refine (hf _).trans ?_
    rw [fixed_via g _ (fun z => g (spread _ z)) (fun _ => rfl), fixed_answer,
      ← fixed_still (ideal_host P pk t (fun e => y (.inr e)) (fun a => y (.inl a)) g)]
    refine congrArg (fun u => fixed (Math.join _ u) _) ?_
    funext c; rcases c with (a | a) | a <;> rfl
  · refine read_through (V := fun _ => K) (V' := fun _ => K) (e := spread (taken key t pk.1)) (fun _ => id)
      (Sum.map_injective.2 ⟨injective_id, fun _ _ e => (Prod.mk.inj e).1⟩) ?_ fun g => ?_
    · rintro (z | x) <;> exact PMF.map_id _
    · exact (fixed_via g _ (fun z => g (spread _ z)) (fun _ => rfl) _).symm
theorem ideal_form : (beside (idealCipher K X) (.random fun _ => unif K)).law (((keyless key b B).game fun _ => unif X).run A ()) =
    (unif ((Seed × X × X) × (B → K))).bind fun u => (unif _).bind fun P => (unif (K ⊕ B → X)).bind fun y =>
      verdict P u.1 u.2 (fun e => y (.inr e)) (fun a => y (.inl a)) A (Common.given (unif K) (· ∉ taken key u.2 u.1.1)) := by
  let G := (keyless key b B).game fun _ => unif X
  have : G.run A () = sample (unif ((Seed × X × X) × (B → K))) >>= fun u =>
      aside G.ν ((A u.1).serve G.host (u, []) >>= fun r => pure r.1) := by rw [bind_aside]; rfl
  rw [this, Env.law_sample_seq]
  refine congrArg _ (funext fun u => ?_)
  obtain ⟨f, hf, e⟩ := law_drawn_aside (ν := fun _ : (Seed × X × X) × In => unif K) (ν' := G.ν) (unif (K → Equiv.Perm X))
    (fun P (x : K × Bool × X) => both (P x.1) x.2) ((A u.1).serve G.host (u, []) >>= fun r => pure r.1)
  exact e.trans (congrArg _ (funext fun P => ideal_run P u.1 u.2 A (f P) (hf P)))
theorem keyless_still : (keyless key b B).Still (fun _ => unif X) 2 := by
  rintro ((c | z) | e | a | x) s h
  · exact ⟨call (Sum.inl (Sum.inl c)), ⟨rfl, two_pos, fun _ => trivial⟩, rfl⟩
  · simp only [System.Sim.game, keyless]
    split_ifs with _ h
    exacts [⟨pure (s.1.2 ⟨_, h⟩), trivial, rfl⟩, ⟨call (Sum.inr (Sum.inl (Sum.inr _))), ⟨rfl, two_pos, fun _ => trivial⟩, rfl⟩,
      ⟨call (Sum.inl (Sum.inr z)), ⟨rfl, two_pos, fun _ => trivial⟩, rfl⟩]
  · exact nomatch h
  · exact a.elim
  · simp only [System.Sim.game, keyless, dif_neg x.2]
    exact ⟨_, by exact ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩, rfl⟩
end Vrf.Qrom.Normal.Cipher
