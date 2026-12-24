import Vrf.Symmetric.AesSum.Proof.Record
/-! # The games on fixed tables, as runs with a record of requests -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function Vrf.Tape
open scoped ENNReal
section
variable {Q Q' M α σ : Type} {R : Q → Type} {R' : Q' → Type} {RM : M → Type}
/-- Oracle calls are answered from tables, and messages are passed on. -/
def strip (G : (x : Q) → R x) : (x : Q ⊕ M) → Prog M RM (Two R RM x) | .inl z => pure (G z) | .inr c => call c
theorem fixed_serve {G : (x : Q) → R x} {G' : (x : Q') → R' x} {H : (x : Q ⊕ M) → σ → Prog Q' R' (Two R RM x × σ)}
    {h : Host RM} (st : Rec RM → σ) (h₁ : ∀ z l, fixed G' (H (.inl z) (st l)) = .pure (G z, st l))
    (h₂ : ∀ c l, fixed G' (H (.inr c) (st l)) = .pure (h l c, st (⟨c, h l c⟩ :: l))) (p : Prog (Q ⊕ M) (Two R RM) α) (l) :
    fixed G' (p.serve H (st l)) = (run h (p.via (strip G)) l).map fun u => (u.1, st u.2) := by
  induction p generalizing l with
  | ret a => exact (PMF.pure_map (fun u : α × Rec RM => (u.1, st u.2)) (a, l)).symm
  | draw d k ih => exact (congrArg d.bind (funext fun b => ih b l)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine (Hop.fixed_bind G' (H x _) _).trans ?_
    cases x with
    | inl z => rw [h₁, PMF.pure_bind]; exact ih _ l
    | inr c => rw [h₂, PMF.pure_bind]; exact (ih _ _).trans (congrArg _ (run_ask h c (fun r => (k r).via (strip G)) l).symm)
theorem fixed_code {I S β : Type} {G : (x : Q) → R x} {G' : (x : Q') → R' x} (c : Quantum.Code I (Two R RM) α Unit R' β)
    (d : PMF S) (inp : S → I) (st : S → Rec RM → c.σ) (h : S → Host RM) (v : S → α × Rec RM → β)
    (first : fixed G' (c.first ()) = d.map fun s => (inp s, st s []))
    (h₁ : ∀ s z l, fixed G' (c.host (.inl z) (st s l)) = .pure (G z, st s l))
    (h₂ : ∀ s x l, fixed G' (c.host (.inr x) (st s l)) = .pure (h s l x, st s (⟨x, h s l x⟩ :: l)))
    (last : ∀ s a l, fixed G' (c.last a (st s l)) = .pure (v s (a, l))) (A : I → Prog (Q ⊕ M) (Two R RM) α) :
    fixed G' (c.run A ()) = d.bind fun s => (run (h s) ((A (inp s)).via (strip G)) []).map (v s) := by
  rw [Quantum.Code.run, Hop.fixed_bind, first, PMF.bind_map]
  refine congrArg _ (funext fun s => ?_)
  rw [comp_apply, Hop.fixed_bind, fixed_serve (st s) (h₁ s) (h₂ s), PMF.bind_map]
  exact congrArg _ (funext fun u => last s u.1 u.2)
theorem calls_strip {G : (x : Q) → R x} {o : Q ⊕ M → Bool} {p : Prog (Q ⊕ M) (Two R RM) α} {n} (hp : Law.Calls o p n) :
    Law.Calls (fun c => o (.inr c)) (p.via (strip G)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih =>
    cases x with
    | inl z => exact calls_mono (ih _ (hp.2 _)) (Nat.sub_le ..)
    | inr c => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem fixed_anyOf {G : (x : Q) → R x} {f : α → Prog Q R Prop} {F : α → Prop} (h : ∀ a, fixed G (f a) = .pure (F a))
    (l : List α) : fixed G (anyOf l f) = .pure (∃ a ∈ l, F a) := by
  induction l with
  | nil => simp [anyOf, Hop.fixed_pure]
  | cons a l ih =>
    show fixed G (f a >>= fun u => anyOf l f >>= fun w => pure (u ∨ w)) = _
    simp only [Hop.fixed_bind, h, ih, Hop.fixed_pure, PMF.pure_bind, List.exists_mem_cons_iff]
theorem fixed_map_pure {G : (x : Q) → R x} {p : Prog Q R α} {a} (h : fixed G p = .pure a) (f : α → σ) :
    fixed G (f <$> p) = .pure (f a) := by rw [Hop.fixed_map, h, PMF.pure_map]
theorem fixed_sample (G : (x : Q) → R x) (d : PMF α) : fixed G (sample d) = d := PMF.bind_pure d
end

namespace Setting
variable (C : Setting) (G : (x : C.Call) → C.Ans x) {α Q' : Type} {R' : Q' → Type}
/-- The cipher on the tables. -/
def cipher (k : C.K) (x : C.X) : C.X := Hop.eval G (C.aes k x)
theorem fixed_aes (k x) : fixed G (C.aes k x) = .pure (C.cipher G k x) :=
  Hop.fixed_eval G (Hop.noDraw_via (C.plain.1 k x) fun _ => Hop.noDraw_call _)
theorem fixed_root (s) : fixed G (left (C.base s)) = .pure (C.root G s) :=
  Hop.fixed_eval G (Hop.noDraw_via (C.plain.2 s) fun _ => Hop.noDraw_call _)
variable {C G} {G' : (x : Q') → R' x} {up : (x : C.Call) → Prog Q' R' (C.Ans x)} {P : C.X → Prog Q' R' C.X} {f : C.X → C.X}
theorem fixed_pair (hu : ∀ x, fixed G' (up x) = .pure (G x)) (hP : ∀ x, fixed G' (P x) = .pure (f x)) (s) :
    fixed G' (C.pair up P s) = .pure (C.keyOf G s f) := by
  simp only [pair, Hop.fixed_bind, fixed_via hu, fixed_root, hP, PMF.pure_bind, Hop.fixed_pure, keyOf]
theorem fixed_value (hu : ∀ x, fixed G' (up x) = .pure (G x)) (hP : ∀ x, fixed G' (P x) = .pure (f x)) (pk x) :
    fixed G' (C.value up P pk x) = .pure (C.val G f pk x) := by
  simp only [value, Hop.fixed_bind, hu, hP, PMF.pure_bind, Hop.fixed_pure, val, edge]
theorem fixed_up (x) : fixed (both G f : (x : C.Call ⊕ C.X) → C.Boxed x) (C.up x) = .pure (G x) := rfl
theorem fixed_box (x) : fixed (both G f : (x : C.Call ⊕ C.X) → C.Boxed x) (C.box x) = .pure (f x) := rfl
variable (C G)
/-- The run of an attacker against the map f, from the seed s. -/
def play (A : C.Sys.Player α) (s : C.Seed) (f : C.X → C.X) : PMF (α × C.Sys.Log) :=
  run (C.answers G (s, C.keyOf G s f) f) ((A (s, C.keyOf G s f)).via (strip G)) []
/-- A value was listed or guessed. -/
def Hit (s : C.Seed) (f : C.X → C.X) (u : C.Word × C.Sys.Log) : Prop :=
  (System.Fresh u.2 u.1.2.1 ∧ C.val G f (s, C.keyOf G s f) u.1.2.1 ∈ u.1.2.2) ∨ C.Early u.2
theorem fixed_lister (A : C.Sys.Player C.Word) (f : C.X → C.X) :
    fixed (both G f : (x : C.Call ⊕ C.X) → C.Boxed x) (C.lister.run A ()) = (unif C.Seed).bind fun s => (C.play G A s f).map
      fun u => (∃ k ∈ u.1.1, C.keyOf G s (C.cipher G k) = C.keyOf G s f) ∨ C.Hit G s f u := by
  refine fixed_code C.lister _ (fun s => (s, C.keyOf G s f)) (fun s l => ((s, C.keyOf G s f), l))
    (fun s => C.answers G (s, C.keyOf G s f) f) _ ?_ (fun _ _ _ => rfl) (fun s => ?_) (fun s a l => ?_) A
  · simp only [lister, fixed_sample, Hop.fixed_bind, fixed_pair fixed_up fixed_box, PMF.pure_bind, Hop.fixed_pure]; rfl
  swap
  · simp only [lister, Hop.fixed_bind, fixed_value fixed_up fixed_box, PMF.pure_bind]
    rw [fixed_anyOf (F := fun k => C.keyOf G s (C.cipher G k) = C.keyOf G s f) fun k => by
      rw [Hop.fixed_map, fixed_pair fixed_up fun x => (fixed_via fixed_up _).trans (C.fixed_aes G k x), PMF.pure_map],
      PMF.pure_bind]
    rfl
  · rintro (x | (a | g) | p) l
    · exact fixed_map_pure (fixed_value fixed_up fixed_box _ _) _
    · exact a.elim
    · rfl
    · exact p.elim
theorem fixed_lists (A : C.Sys.Player C.Word) : fixed G ((C.Sys.game C.lists).run A ()) =
    (unif (C.K × C.Seed)).bind fun z => (C.play G A z.2 (C.cipher G z.1)).map
      fun u => z.1 ∈ u.1.1 ∨ C.Hit G z.2 (C.cipher G z.1) u := by
  have hu (x) : fixed G (call x) = .pure (G x) := rfl
  refine fixed_code (C.Sys.game C.lists) _ (fun z : C.K × C.Seed => (z.2, C.keyOf G z.2 (C.cipher G z.1)))
    (fun z l => ((z.2, C.keyOf G z.2 (C.cipher G z.1)), z.1, l))
    (fun z => C.answers G (z.2, C.keyOf G z.2 (C.cipher G z.1)) (C.cipher G z.1)) _ ?_ (fun _ _ _ => rfl) (fun s => ?_)
    (fun s a l => ?_) A
  · refine (Hop.fixed_map _ _ _).trans ?_
    simp only [fixed_sample, Hop.fixed_bind, fixed_pair hu (C.fixed_aes G _), PMF.pure_bind, Hop.fixed_pure, unif_prod]
    refine ext_mean fun φ => (mean_map _ _ _).trans ?_
    simp only [mean_map, mean_bind, mean_pure]; rfl
  swap
  · simp only [System.game, lists, Hop.fixed_bind, fixed_value hu (C.fixed_aes G _), PMF.pure_bind]
    rfl
  · rintro (x | (a | g) | p) l
    · exact fixed_map_pure (fixed_map_pure (fixed_value hu (C.fixed_aes G _) _ _) _) _
    · exact a.elim
    · rfl
    · exact p.elim
end Setting
end Vrf.Symmetric.AesSum
