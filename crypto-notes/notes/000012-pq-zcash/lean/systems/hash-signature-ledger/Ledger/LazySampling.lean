import Ledger.GenericSoundness
/-! Lazy sampling is a uniform function on any list of points that holds those asked. -/
namespace Hide
open Function
variable {τ : Type} [DecidableEq τ] {N : Nat}
mutual
def Tm.ev (ω : K τ Nat → Nat) : Tm τ → Nat
  | .w n => n | .atom i => ω (.atom i) | .h t a => ω (.call t (Tm.evs ω a))
def Tm.evs (ω : K τ Nat → Nat) : List (Tm τ) → List Nat
  | [] => [] | x :: a => x.ev ω :: Tm.evs ω a
end
omit [DecidableEq τ] in
theorem Tm.evs_eq (ω : K τ Nat → Nat) : ∀ a, Tm.evs ω a = a.map (Tm.ev ω)
  | [] => rfl | x :: a => by simp [Tm.evs, Tm.evs_eq ω a]
def Play.run (ω : K τ Nat → Nat) : Play τ → Bool
  | .ret b => b
  | .ask t a k => (k (ω (.call t a))).run ω
  | .shw x k => (k (x.ev ω)).run ω
  | .dec x k => (k (x.ev ω)).run ω
  | .test x y k => (k (x.ev ω = y.ev ω)).run ω
def O.run (ω : K τ Nat → Nat) : O τ → Bool
  | .ret b => b | .ask c k => (k (ω c)).run ω | .coin k => (k 0).run ω | .note _ _ k | .flag _ _ k => k.run ω
def O.supp (N : Nat) : O τ → List (K τ Nat)
  | .ret _ => [] | .ask c k => c :: (List.range N).flatMap fun v => (k v).supp N
  | .coin k => (List.range N).flatMap fun v => (k v).supp N | .note _ _ k | .flag _ _ k => k.supp N
def O.Pure : O τ → Prop
  | .ret _ => True | .ask _ k => ∀ v, (k v).Pure | .coin _ => False | .note _ _ k | .flag _ _ k => k.Pure
def ind (a b : Bool) : ℚ := if a = b then 1 else 0
theorem pr_eager (hN : 0 < N) (b) (p : O τ) : p.Pure → ∀ (T : Table τ) (s : List (K τ Nat)), (∀ c v, T c = some v → v < N) →
    (∀ c ∈ p.supp N, T c = none → c ∈ s) →
    pr N b p T = Ex N s fun ω => ind (p.run fun c => (T c).getD (ω c)) b := by
  induction p with
  | ret a => intro _ T s _ _; simp only [pr, O.run, Ex_const hN]; rfl
  | coin => exact False.elim
  | note q z k ih => exact ih
  | flag q z k ih => exact ih
  | ask c k ih =>
    intro hp T s hT hs
    have sub : ∀ v < N, ∀ x ∈ (k v).supp N, x ∈ (O.ask c k).supp N := fun v hv x hx =>
      List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, hx⟩)
    simp only [pr, O.run]
    cases h : T c with
    | some v => exact ih v (hp v) T s hT fun x hx => hs x (sub v (hT c v h) x hx)
    | none =>
      rw [Ex_front s c (hs c (by simp [O.supp]) h)]
      refine avg_congr fun v hv => ?_
      rw [ih v (hp v) _ (s.erase c)]
      · congr 1; funext ω
        have : (fun x => (update T c (some v) x).getD (ω x)) = fun x => (T x).getD (update ω c v x) := by
          funext x; by_cases e : x = c
          · subst e; simp [h]
          · simp [update_of_ne e]
        simp [this]
      · intro x u; by_cases e : x = c
        · subst e; simp; rintro rfl; exact hv
        · rw [update_of_ne e]; exact hT x u
      · intro x hx; by_cases e : x = c
        · subst e; simp
        · rw [update_of_ne e]; exact fun h => (List.mem_erase_of_ne e).2 (hs x (sub v hv x hx) h)
omit [DecidableEq τ] in
mutual
theorem evR_run (ω : K τ Nat → Nat) : ∀ (x : Tm τ) k, (evR x k).run ω = (k (x.ev ω)).run ω ∧ ((∀ v, (k v).Pure) → (evR x k).Pure)
  | .w n, k => ⟨rfl, fun h => h n⟩
  | .atom i, k => ⟨rfl, fun h => h⟩
  | .h t a, k => by
    simp only [evR, Tm.ev]; exact ⟨(evRs_run ω a _).1, fun h => (evRs_run ω a _).2 fun _ => h⟩
theorem evRs_run (ω : K τ Nat → Nat) : ∀ (a : List (Tm τ)) k, (evRs a k).run ω = (k (Tm.evs ω a)).run ω ∧ ((∀ v, (k v).Pure) → (evRs a k).Pure)
  | [], k => ⟨rfl, fun h => h []⟩
  | x :: a, k => by
    simp only [evRs, Tm.evs]
    exact ⟨by rw [(evR_run ω x _).1, (evRs_run ω a _).1], fun h => (evR_run ω x _).2 fun _ => (evRs_run ω a _).2 fun _ => h _⟩
end
omit [DecidableEq τ] in
theorem real_run (ω : K τ Nat → Nat) (p : Play τ) : (real p).run ω = p.run ω ∧ (real p).Pure := by
  induction p with
  | ret => exact ⟨rfl, trivial⟩
  | ask t a k ih => exact ⟨(ih _).1, fun v => (ih v).2⟩
  | shw x k ih => exact ⟨by rw [real, (evR_run ω x _).1]; exact (ih _).1, (evR_run ω x _).2 fun v => (ih v).2⟩
  | dec x k ih => exact ⟨by rw [real, (evR_run ω x _).1]; exact (ih _).1, (evR_run ω x _).2 fun v => (ih v).2⟩
  | test x y k ih => exact ⟨by rw [real, (evR_run ω x _).1, (evR_run ω y _).1]; exact (ih _).1,
      (evR_run ω x _).2 fun v => (evR_run ω y _).2 fun v => (ih _).2⟩
/-- `sound` with the real side as an average over functions. -/
theorem sound_eager {Q Z} (hN : 0 < N) (p : Play τ) (hb : Bounded N Q Z (ideal p .init) fun _ => none)
    (s : List (K τ Nat)) (hs : (real p).supp N ⊆ s) :
    |Ex N s (fun ω => if p.run ω then 1 else 0) - pr N true (ideal p .init) (fun _ => none)| ≤ Q * Z / N := by
  have := sound hN p hb
  rw [pr_eager hN true _ (real_run (fun _ => 0) p).2 _ s (by simp) fun c hc _ => hs hc] at this
  simp only [Option.getD_none, (real_run _ p).1] at this
  exact this
end Hide
