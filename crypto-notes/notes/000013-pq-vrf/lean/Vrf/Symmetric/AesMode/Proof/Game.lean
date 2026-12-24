import Vrf.Symmetric.AesMode.Proof.Bound
import Vrf.Symmetric.AesSum.Proof.Game
import Vrf.Symmetric.AesSum.Proof.Pick
/-! # The game on fixed tables as a run with a record, and an attacker that requests each input it guessed -/
noncomputable section
namespace Vrf.Symmetric.AesMode.Setting
open Classical Common Vrf.Core Function Vrf.Tape
open AesSum (calls_mono calls_map calls_serve calls_serve_one leaves_serve fixed_sample fixed_anyOf note fixed_note Picks)
open scoped ENNReal
attribute [-instance] instDecidableEqSum
variable {C : Setting} (g : C.PK × C.In → C.A × C.X) {α : Type}
def tables (E : C.Key → Equiv.Perm C.X) : (x : C.Call) → C.Ans x := AesSum.both (fun x => Core.both (E x.1) x.2) g
theorem fixed_pair (ω : C.Tp) (s) : fixed (tables g ω.2) (C.pair ω.1 s) = .pure (keyOf ω s) := rfl
theorem fixed_value (ω : C.Tp) (pk x) : fixed (tables g ω.2) (C.value ω.1 pk x) = .pure (val g pk ω x) := rfl
/-- The requests in a record. -/
def logOf (l : Rec C.Rep) : C.Sys.Log := l.filterMap fun | ⟨.inr c, r⟩ => .some ⟨c, r⟩ | _ => none
theorem suffix_logOf {l : Rec C.Rep} {e L} (h : e :: L <:+ logOf l) : ∃ l', ⟨.inr e.1, e.2⟩ :: l' <:+ l ∧ logOf l' = L := by
  induction l with
  | nil => simp [logOf] at h
  | cons a l ih =>
    have up (h : e :: L <:+ logOf l) : ∃ l', ⟨.inr e.1, e.2⟩ :: l' <:+ a :: l ∧ logOf l' = L :=
      (ih h).imp fun _ h => ⟨h.1.trans (List.suffix_cons _ _), h.2⟩
    obtain ⟨c | c, r⟩ := a
    · exact up h
    · rcases List.suffix_cons_iff.1 (show e :: L <:+ ⟨c, r⟩ :: logOf l from h) with h | h
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h; exact ⟨l, List.suffix_refl _, rfl⟩
      · exact up h
/-- A guess at an input that had not been requested is right. -/
def Right (pk : C.PK) (ω : C.Tp) (l : Rec C.Rep) : Prop := ∃ x y l', ⟨.inr (.act (.inr (x, y))), ()⟩ :: l' <:+ l ∧
  ¬ asked l' x ∧ val g pk ω x = y
theorem lists_le (A : C.Sys.Player (List C.X)) (E) : mean (fixed (tables g E) ((C.Sys.game C.lists).run A ())) ind ≤
    mean (unif C.X) fun k => mean (unif C.Seed) fun s => mean (run (host g (s, keyOf (k, E) s) (k, E)) (A (s, keyOf (k, E) s)) [])
      fun u => ind (k ∈ u.1 ∨ Right g (s, keyOf (k, E) s) (k, E) u.2) := by
  refine (mean_bind _ _ _).le.trans (mean_mono _ fun k _ => (mean_bind _ _ _).le.trans (mean_mono _ fun s _ => ?_))
  show mean (fixed (tables g E) ((A (s, keyOf (k, E) s)).serve C.Sys.host ((s, keyOf (k, E) s), k, logOf []) >>= fun r =>
    C.lists r.1 r.2)) ind ≤ _
  rw [Hop.fixed_bind, fixed_record (h := host g (s, keyOf (k, E) s) (k, E)) (fun l => ((s, keyOf (k, E) s), k, logOf l)),
    mean_bind, mean_map]
  · refine mean_mono _ fun u _ => ?_
    rw [lists, Hop.fixed_map, System.foretells, fixed_anyOf (F := fun L : C.Sys.Log => ∃ x y, ∃ L' : C.Sys.Log, L = ⟨.act (.inr (x, y)), ()⟩ :: L' ∧
      System.Fresh L' x ∧ val g (s, keyOf (k, E) s) (k, E) x = y), mean_map, mean_pure]
    · refine ind_mono (Or.imp_right fun ⟨_, hL, x, y, L', e, fr, v⟩ => ?_)
      obtain ⟨l', s', rfl⟩ := suffix_logOf (e ▸ (List.mem_tails _ _).1 hL)
      exact ⟨x, y, l', s', fun ⟨r, hr⟩ => fr.2 r (List.mem_filterMap.2 ⟨_, hr, rfl⟩), v⟩
    · rintro (_ | ⟨⟨x | (a | ⟨x, y⟩) | p, r⟩, L⟩)
      · exact congrArg PMF.pure (by simp)
      · exact congrArg PMF.pure (by simp)
      · exact a.elim
      · refine congrArg PMF.pure (propext ⟨fun h => ⟨x, y, L, rfl, h.1, Option.some.inj h.2⟩, ?_⟩)
        rintro ⟨_, _, _, ⟨⟩, h⟩; exact ⟨h.1, congrArg _ h.2⟩
      · exact p.elim
  · rintro ((c | z) | (x | (a | z) | p)) l
    · rfl
    · rfl
    · rfl
    · exact a.elim
    · rfl
    · exact p.elim

def named : C.Msg → List C.In → List C.In | .inr (.act (.inr z)), l => z.1 :: l | _, l => l
def track (x : C.Msg) (l : List C.In) : Prog C.Msg C.Rep (C.Rep x × List C.In) := (·, named x l) <$> call x
def guessed : Rec C.Rep → List C.In | [] => [] | e :: l => named e.1 (guessed l)
def askAll : List C.In → Prog C.Msg C.Rep Unit | [] => pure () | x :: l => .ask (.inr (.output x)) fun _ => askAll l
/-- The attacker, followed by a request for each of the last n inputs that it guessed. -/
def ext (n : ℕ) (p : Prog C.Msg C.Rep α) : Prog C.Msg C.Rep α := p.serve track [] >>= fun r => (fun _ => r.1) <$> askAll (r.2.take n)
theorem run_track (h : Host C.Rep) (p : Prog C.Msg C.Rep α) (l) :
    run h (p.serve track (guessed l)) l = (run h p l).map fun u => ((u.1, guessed u.2), u.2) := by
  induction p generalizing l with
  | ret a => exact (PMF.pure_map (fun u : α × Rec C.Rep => ((u.1, guessed u.2), u.2)) (a, l)).symm
  | draw d k ih => exact (congrArg d.bind (funext fun b => ih b l)).trans (PMF.map_bind ..).symm
  | ask x k ih => rw [run_ask, ← ih]; exact run_ask h x (fun r => (k r).serve track (named x (guessed l))) l
theorem run_askAll (h : Host C.Rep) (xs : List C.In) (l) :
    ∀ u ∈ (run h (askAll xs) l).support, l <:+ u.2 ∧ ∀ x ∈ xs, asked u.2 x := by
  induction xs generalizing l with
  | nil => intro u hu; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu; simp
  | cons x xs ih =>
    intro u hu
    rw [askAll, run_ask] at hu
    obtain ⟨a, b⟩ := ih _ u hu
    exact ⟨(List.suffix_cons _ _).trans a, List.forall_mem_cons.2 ⟨⟨_, a.subset List.mem_cons_self⟩, b⟩⟩
theorem guessed_le (l : Rec C.Rep) : (guessed l).length ≤ l.countP (C.guesses ·.1) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨c | (x | (a | z) | p), r⟩ := e <;> rw [List.countP_cons]
    · exact ih.trans (Nat.le_add_right _ _)
    · exact ih
    · exact a.elim
    · exact Nat.succ_le_succ ih
    · exact p.elim
theorem mem_guessed {l : Rec C.Rep} {x y} (h : ⟨.inr (.act (.inr (x, y))), ()⟩ ∈ l) : x ∈ guessed l := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    rcases List.mem_cons.1 h with rfl | h'
    · exact List.mem_cons_self
    · obtain ⟨c | (x | (a | z) | p), r⟩ := e
      · exact ih h'
      · exact ih h'
      · exact a.elim
      · exact List.mem_cons_of_mem _ (ih h')
      · exact p.elim
theorem right_le (pk ω) {p : Prog C.Msg C.Rep (List C.X)} {n} (hp : Law.Calls C.guesses p n) :
    mean (run (host g pk ω) p []) (fun u => ind (ω.1 ∈ u.1 ∨ Right g pk ω u.2)) ≤
      mean (run (host g pk ω) (ext n p) []) fun u => ind (ω.1 ∈ u.1 ∨ Won g pk ω u.2) := by
  have := run_track (host g pk ω) p []
  unfold run at this
  rw [ext, run, run, mean_lawWith_seq, show p.serve track [] = p.serve track (guessed []) from rfl, this, mean_map]
  refine mean_mono _ fun u hu => ?_
  rw [mean_lawWith_map]
  refine le_mean _ fun v hv => ind_mono (Or.imp_right fun ⟨x, y, l', s, fr, e⟩ => ?_)
  obtain ⟨a, b⟩ := run_askAll _ _ _ v hv
  refine ⟨x, y, l', s.trans a, fr, b x ?_, e⟩
  rw [List.take_of_length_le ((guessed_le _).trans (count_le hp u hu))]
  exact mem_guessed (s.subset List.mem_cons_self)
theorem calls_askAll {o : C.Msg → Bool} {c : ℕ} (ho : ∀ x, (o (.inr (.output x))).toNat ≤ c) (xs : List C.In) :
    Law.Calls o (askAll xs) (c * xs.length) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have := ho x
    exact ⟨by rw [List.length_cons, mul_add]; omega, fun _ => calls_mono ih (by rw [List.length_cons, mul_add]; omega)⟩
theorem calls_ext {o : C.Msg → Bool} {c m : ℕ} (ho : ∀ x, (o (.inr (.output x))).toNat ≤ c) {p : Prog C.Msg C.Rep α}
    (hp : Law.Calls o p m) (n) : Law.Calls o (ext n p) (m + c * n) :=
  Hop.calls_add (one_mul m ▸ calls_serve_one (fun x s => calls_map (Hop.calls_call _ (by simp)) _) hp _) fun r =>
    calls_map (calls_mono (calls_askAll ho _) (Nat.mul_le_mul_left _ (List.length_take_le ..))) _
theorem leaves_ext {P : α → Prop} {p : Prog C.Msg C.Rep α} (hp : Leaves P p) (n) : Leaves P (ext n p) := by
  have := leaves_serve (h := track) hp []
  unfold ext
  generalize p.serve track [] = u at this
  induction u with
  | ret a =>
    show Leaves P ((fun _ => a.1) <$> askAll _)
    generalize a.2.take n = xs
    induction xs with
    | nil => exact this
    | cons x xs ih => exact fun _ => ih
  | draw d k ih => exact fun b => ih b (this b)
  | ask x k ih => exact fun b => ih b (this b)

/-! ## The hashes of a run -/
def ans (pk : C.PK) (k : C.X) : (x : C.Msg) → Prog C.Call C.Ans (C.Rep x)
  | .inl x => call x
  | .inr (.output x) => Option.some <$> C.value k pk x
  | .inr (.act (.inr _)) => pure ()
  | .inr (.act (.inl a)) => a.elim
  | .inr (.peek p) => p.elim
def whole (A : C.PK → Prog C.Msg C.Rep α) : Prog C.Call C.Ans α := do
  let k ← sample (unif C.X); let s ← sample (unif C.Seed); let y ← C.pair k s; (A (s, y)).via (ans (s, y) k)
def notes (pk : C.PK) : Rec C.Rep → List ((C.PK × C.In) × C.A × C.X)
  | [] => []
  | ⟨.inl (.inr z), _⟩ :: l => (z, g z) :: notes pk l
  | ⟨.inr (.output x), _⟩ :: l => ((pk, x), g (pk, x)) :: notes pk l
  | _ :: l => notes pk l
theorem mem_notes {pk} {l : Rec C.Rep} {x} (h : asked l x) : ((pk, x), g (pk, x)) ∈ notes g pk l := by
  obtain ⟨r, h⟩ := h
  induction l with
  | nil => cases h
  | cons e l ih =>
    rcases List.mem_cons.1 h with rfl | h'
    · exact List.mem_cons_self
    · obtain ⟨(c | z) | (x | a | p), r⟩ := e
      · exact ih h'
      · exact List.mem_cons_of_mem _ (ih h')
      · exact List.mem_cons_of_mem _ (ih h')
      · exact ih h'
      · exact ih h'
theorem mean_whole (A : C.PK → Prog C.Msg C.Rep α) (E) (φ : List ((C.PK × C.In) × C.A × C.X) → ℝ≥0∞) :
    mean (fixed (tables g E) ((whole A).serve note [])) (fun r => φ r.2) =
    mean (unif C.X) fun k => mean (unif C.Seed) fun s => mean (run (host g (s, keyOf (k, E) s) (k, E)) (A (s, keyOf (k, E) s)) [])
      fun u => φ (notes g (s, keyOf (k, E) s) u.2) := by
  refine (mean_bind _ _ _).trans (mean_congr _ fun k _ => (mean_bind _ _ _).trans (mean_congr _ fun s _ => ?_))
  show mean (fixed (tables g E) (((A (s, keyOf (k, E) s)).via (ans (s, keyOf (k, E) s) k)).serve note
    (notes g (s, keyOf (k, E) s) []))) _ = _
  rw [Common.serve_via, fixed_record (h := host g (s, keyOf (k, E) s) (k, E)) (notes g (s, keyOf (k, E) s)), mean_map]
  rintro ((c | z) | (x | (a | z) | p)) l
  · rfl
  · rfl
  · rfl
  · exact a.elim
  · rfl
  · exact p.elim
theorem calls_whole {A : C.PK → Prog C.Msg C.Rep α} {h n} (hh : ∀ pk, Law.Calls C.hashes (A pk) h)
    (hn : ∀ pk, Law.Calls C.requests (A pk) n) : Law.Calls Sum.isRight (whole A) (h + n) := by
  intro k _ s _
  refine ⟨Nat.zero_le _, fun y => ⟨Nat.zero_le _, fun y' => ?_⟩⟩
  show Law.Calls _ ((A _).via (ans _ k)) (h + n)
  generalize hp : A _ = p
  have a := hp ▸ hh _; have b := hp ▸ hn _
  clear hp hh hn
  induction p generalizing h n with
  | ret a => trivial
  | draw d f ih => exact fun x hx => ih x (a x hx) (b x hx)
  | ask x f ih =>
    have a1 := a.1; have b1 := b.1
    rcases x with (c | z) | (x | (e | z) | e)
    · exact ⟨Nat.zero_le _, fun r => ih r (a.2 r) (b.2 r)⟩
    · exact ⟨le_add_right a1, fun r => calls_mono (ih r (a.2 r) (b.2 r)) (by simp [hashes, requests] at *; omega)⟩
    · exact ⟨le_add_left b1, fun r => ⟨Nat.zero_le _, fun v =>
        calls_mono (ih _ (a.2 _) (b.2 _)) (by simp [hashes, requests] at *; omega)⟩⟩
    · exact e.elim
    · exact ih _ (a.2 _) (b.2 _)
    · exact e.elim
end Vrf.Symmetric.AesMode.Setting
