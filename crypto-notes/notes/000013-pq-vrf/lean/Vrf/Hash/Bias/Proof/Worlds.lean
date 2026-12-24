import Vrf.Hash.Bias.Proof.Bridge
import Vrf.Hash.Bias.Proof.Tables
import Common.Hops.Proof.ReprogramMany
import Quantum.Proof.ReprogramTop
/-! Registration with a later draw: the real run, and the run where named points get new values at the draw. -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook
open scoped ENNReal
variable {X Y K B ι Q G α γ σ Show : Type} {R : Q → Type} {RG : G → Type}

theorem serve_fixed {h : (x : Q) → σ → Prog G RG (R x × σ)} {s : σ} {g : (x : Q) → Prog G RG (R x)}
    (e : ∀ x, h x s = (·, s) <$> g x) (p : Prog Q R α) : p.serve h s = (·, s) <$> p.via g := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, via_bind, via_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, via_bind, via_call, e, bind_map_left, _root_.map_bind, ih]
/-- The answers after the registration f. -/
def settled (f : K × B) : (c : X ⊕ K) → Program X Y (Two (fun _ => Y) (fun _ => B) c)
  | .inl x => call x
  | .inr _ => pure f.2
def askit (B : Type) (x : X) : ReprogramMany.Player X B Y Y := call (R := ReprogramMany.Call.Reply Y) (.ask x)
variable (β : K → PMF B) (spot : K × B → X → Option ι) (pts : K × B → List X)
def resets : (c : X ⊕ K) → Option (K × B) → ReprogramMany.Player X B Y (Two (fun _ => Y) (fun _ => B) c × Option (K × B))
  | .inl x, s => (·, s) <$> askit B x
  | .inr k, s => s.elim ((fun r => (r.2, some (k, r.2))) <$>
      call (R := ReprogramMany.Call.Reply Y) (.set ((β k).map fun b => (pts (k, b), b)))) fun f => pure (f.2, s)
abbrev Kept (K B ι Y : Type) := Option ((K × B) × (ι → Y))
def stored (s : Kept K B ι Y) (x : X) : Option Y := s.bind fun f => (spot f.1 x).map f.2
def reading (s : Kept K B ι Y) : Reading X Y X Y := fun x => (stored spot s x).elim (.inr (x, id)) .inl
theorem direct_reading (s : Kept K B ι Y) : (reading spot s).direct = reads (stored spot s) := funext fun x => by
  unfold Reading.direct reading reads; cases stored spot s x <;> rfl
variable [Fintype Y] [Nonempty Y] [Fintype ι] [DecidableEq ι]
local notation "ν" => fun _ => unif Y
def fresh (k : K) : PMF (B × (ι → Y)) := (β k).bind fun b => (unif (ι → Y)).map (b, ·)
def ideal : (c : X ⊕ K) → Kept K B ι Y → Program X Y (Two (fun _ => Y) (fun _ => B) c × Kept K B ι Y)
  | .inl x, s => (·, s) <$> (reading spot s).direct x
  | .inr k, s => s.elim ((fun r => (r.1, some ((k, r.1), r.2))) <$> sample (fresh β k)) fun f => pure (f.1.2, s)
theorem law_askit (b : Bool) (p : Program X Y α) (T) : ReprogramMany.law b (p.via (askit B)) T = lazy ν p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun c => ih c T)
  | ask x k ih =>
    show ReprogramMany.law b (.ask (.ask x) fun y => (k y).via (askit B)) T = _
    rw [ReprogramMany.law, lazy]; simp only [ih]; cases T x <;> rfl
omit [Fintype Y] [Nonempty Y] in
theorem sets_askit (e) (p : Program X Y α) (m) : ReprogramMany.Sets e (p.via (askit B)) m := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ih
omit [Fintype Y] [Nonempty Y] in
theorem calls_askit {p : Program X Y α} {n} (h : Law.Plain (fun _ => true) p n) (c) : Law.Calls c (p.via (askit B)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw => cases h
  | ask x k ih => exact ⟨(Bool.toNat_le _).trans h.2.1, fun r =>
      Law.calls_mono (ih _ (h.2.2 _)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
variable (A : Owner X Y K B Show) (f : K × B)
omit [Fintype Y] [Nonempty Y] in
theorem real_some : A.serve (register β) (some f) = (·, some f) <$> A.via (settled f) :=
  serve_fixed (fun | .inl _ => rfl | .inr _ => rfl) A
omit [Fintype Y] [Nonempty Y] in
theorem resets_some : A.serve (resets β pts) (some f) = (·, some f) <$> (A.via (settled f)).via (askit B) := by
  rw [via_via]; exact serve_fixed (fun | .inl _ => rfl | .inr _ => rfl) A
theorem ideal_some (ω : ι → Y) : A.serve (ideal β spot) (some (f, ω)) =
    (·, some (f, ω)) <$> (A.via (settled f)).via (reads (stored spot (some (f, ω)))) := by
  rw [via_via]
  exact serve_fixed (fun | .inl x => by simp [ideal, settled, direct_reading] | .inr _ => rfl) A
variable (fin : Show → Option (K × B) → Program X Y α)
theorem world_false (T) : ReprogramMany.law false (A.serve (resets β pts) none >>= fun r => (fin r.1 r.2).via (askit B)) T =
    lazy ν (A.serve (register β) none >>= fun r => fin r.1 r.2) T := by
  induction A generalizing T with
  | ret a => exact law_askit ..
  | draw q k ih => exact congrArg q.bind (funext fun c => ih c T)
  | ask c k ih =>
    cases c with
    | inl x =>
      show ReprogramMany.law _ (.ask (.ask x) fun y => (k y).serve _ none >>= _) T = lazy _ (.ask x fun y => (k y).serve _ none >>= _) T
      rw [ReprogramMany.law, lazy]; simp only [ih]; cases T x <;> rfl
    | inr c =>
      show (((β c).map _).bind fun z : List X × B => ReprogramMany.law _ ((k z.2).serve _ (some (c, z.2)) >>= _) _) =
        (β c).bind fun b => lazy _ ((k b).serve _ (some (c, b)) >>= _) T
      rw [PMF.bind_map]
      refine congrArg _ (funext fun b => ?_)
      simp only [Function.comp, resets_some, real_some, bind_map_left, ← via_bind, law_askit]; simp
variable {spot pts}
theorem world_true (hs : ∀ f, Names (spot f)) (hp : ∀ f x, x ∈ pts f ↔ (spot f x).isSome) (T) :
    ReprogramMany.law true (A.serve (resets β pts) none >>= fun r => (fin r.1 r.2).via (askit B)) T =
    lazy ν (A.serve (ideal β spot) none >>= fun r => (fin r.1 (r.2.map (·.1))).via (reading spot r.2).direct) T := by
  induction A generalizing T with
  | ret a => exact (law_askit ..).trans (congrArg (lazy _ · T) (via_self _).symm)
  | draw q k ih => exact congrArg q.bind (funext fun c => ih c T)
  | ask c k ih =>
    cases c with
    | inl x =>
      show ReprogramMany.law _ (.ask (.ask x) fun y => (k y).serve _ none >>= _) T = lazy _ (.ask x fun y => (k y).serve _ none >>= _) T
      rw [ReprogramMany.law, lazy]; simp only [ih]; cases T x <;> rfl
    | inr c =>
      show (((β c).map _).bind fun z : List X × B => ReprogramMany.law _ ((k z.2).serve _ (some (c, z.2)) >>= _) _) =
        (fresh β c).bind fun b => lazy _ ((k b.1).serve _ (some ((c, b.1), b.2)) >>= _) T
      rw [PMF.bind_map, fresh, PMF.bind_bind]
      refine congrArg _ (funext fun b => ?_)
      simp only [Function.comp, resets_some, ideal_some, bind_map_left, ← via_bind, law_askit, PMF.bind_map, direct_reading,
        lazy_reads, Option.map_some]
      rw [← fill_all (hs (c, b)) _ fun x i h => by simp [hp, h]]
      refine congrArg _ (funext fun ω => congrArg _ (funext fun x => ?_))
      cases h : spot (c, b) x <;> simp [lay, stored, hp, h]
/-- The registration and the draw have one law in both runs. -/
theorem state_same (φ : Option (K × B) → ℝ≥0∞) (T) : mean (lazy ν (A.serve (ideal β spot) none) T) (fun r => φ (r.2.map (·.1))) =
    mean (lazy ν (A.serve (register β) none) T) fun r => φ r.2 := by
  induction A generalizing T with
  | ret a => show mean (.pure _) _ = mean (.pure _) _; simp
  | draw q k ih => show mean (q.bind _) _ = mean (q.bind _) _; simp only [mean_bind]; exact mean_congr _ fun b _ => ih b T
  | ask c k ih =>
    cases c with
    | inl x =>
      show mean (lazy _ (.ask x fun y => (k y).serve _ none) T) _ = mean (lazy _ (.ask x fun y => (k y).serve _ none) T) _
      cases h : T x with
      | some y => rw [ask_some _ h, ask_some _ h, ih]
      | none => simp only [ask_none _ h, mean_bind, ih]
    | inr c =>
      show Common.mean ((fresh β c).bind fun b => lazy _ ((k b.1).serve _ (some ((c, b.1), b.2))) T) _ =
        Common.mean ((β c).bind fun b => lazy _ ((k b).serve _ (some (c, b))) T) _
      simp only [fresh, ideal_some, real_some, mean_bind, mean_map, lazy_map, Option.map_some, mean_const]
omit [Fintype Y] [Nonempty Y] in
theorem sets_once {e : ℝ≥0∞} (h : ∀ k x, mean (β k) (fun b => ind (x ∈ pts (k, b))) ≤ e) :
    ReprogramMany.Sets e (A.serve (resets β pts) none >>= fun r => (fin r.1 r.2).via (askit B)) 1 := by
  induction A with
  | ret a => exact sets_askit ..
  | draw q k ih => exact fun b _ => ih b
  | ask c k ih =>
    cases c with
    | inl x => exact ih
    | inr c =>
      refine ⟨one_pos, fun x => ?_, fun z _ => ?_⟩
      · rw [← mean_ind_true, mean_map, mean_map]; exact h c x
      · show ReprogramMany.Sets e ((k z.2).serve _ (some (c, z.2)) >>= _) _
        simp only [resets_some, bind_map_left, ← via_bind, sets_askit]
/-- The rule on reprogrammed lists, for a program in its frame. -/
theorem redrawn (o : Q → Bool) (n : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) : Both (α := α) (R := R) o
    (fun A q => ReprogramMany.Resists (Frame.mark o) (framed fun _ : Unit => A) 1 n 1 μ 0 ((q + n) * μ))
    fun A q => ReprogramMany.Resists (Frame.mark o) (framed fun _ : Unit => A) 1 n 1 μ √((q + n) * μ) ((q + n) * μ) := by
  refine ⟨fun A q hA => ?_, fun A q d k hA => ?_⟩
  · simpa using ReprogramMany.counted _ _ _ _ q 1 n 1 μ hμ (relayed.2 _ Unit _ _ (fun _ => A) o q fun _ => hA)
  · have := reprogramManyRule _ _ A.framed _ 1 q d k ((framed_holds _ _ _ _ A o 1 q d k).2 hA) 1 n 1 μ hμ
    rw [framed_shadow] at this
    simpa [add_assoc, add_comm n, add_comm (n : ℝ)] using this
end Vrf.Hash.Bias
