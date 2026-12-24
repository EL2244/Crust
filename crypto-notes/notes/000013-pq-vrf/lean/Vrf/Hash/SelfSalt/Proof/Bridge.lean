import Vrf.Math.Database.Statement
import Vrf.Hash.Bias.Proof.Relay
import Common.Hops.Proof.BoxBase
/-! From a game on the oracle to the database game. Code runs before and after the adversary, some answers are fixed in
advance, and the record holds a list of points named at the end. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum Quantum.Textbook Vrf.Database Vrf.Hash.Bias Common.Hop.Rule
open scoped ENNReal
variable {X Y I α β σ ι : Type}
abbrev Db (X Y α : Type) := Prog (Call X Empty) (Call.Reply Y Unit) α
def asks (F : X → Option Y) (x : X) : Db X Y Y := (F x).elim (.ask (.ask x) .ret) pure
def reads (F : X → Option Y) (x : X) : Program X Y Y := (F x).elim (call x) pure
def looks : List X → Db X Y Bool | [] => pure true | x :: l => .ask (.look x) fun _ => looks l
variable (F : X → Option Y) (pre : Program X Y I) (post : I → α → Program X Y β) (pts : β → List X)
@[reducible] def layer : Layer I (fun _ : X => Y) α Unit (Call.Reply (X := X) (K := Empty) Y Unit) Bool :=
  ⟨Option I, Empty, fun _ => Unit, fun _ => .pure (), fun _ => up ((fun i => (i, some i)) <$> pre.via (asks F)),
    fun x s => (·, s) <$> up (asks F x), fun a s => s.elim (pure true) fun i => up ((post i a).via (asks F) >>= fun b => looks (pts b))⟩
theorem layer_run (A : I → Program X Y α) : (layer F pre post pts).run A () =
    (pre >>= fun i => A i >>= post i).via (asks F) >>= fun b => looks (pts b) := by
  have e : ((layer F pre post pts).first () >>= fun y => (A y.1).serve (layer F pre post pts).host y.2 >>= fun r =>
      (layer F pre post pts).last r.1 r.2) = up ((pre >>= fun i => A i >>= post i).via (asks F) >>= fun b => looks (pts b)) := by
    show (up _ >>= fun y : I × Option I => (A y.1).serve (fun x s => (·, s) <$> up (asks F x)) y.2 >>= _) = _
    simp only [Hop.Rule.serve_via, up, Common.via_bind, Common.via_map, Common.via_via, bind_map_left, LawfulMonad.bind_assoc, layer,
      Option.elim]
  rw [Layer.run, e]
  refine (congrArg (Prod.fst <$> ·) ((serve_keeps ..).trans (down_up ..))).trans ?_
  simp
theorem calls_up {G : Type} {RG : G → Type} {c : G → Bool} {p : Prog G RG β} {n} (h : Law.Calls c p n) :
    Law.Calls (onBelow c) (up p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_asks {c} {p : Program X Y β} {n} (h : Calls p n) : Law.Calls c (p.via (asks F)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    show Law.Calls c ((asks F x).bind _) n
    unfold asks
    cases F x with
    | some y => exact Law.calls_mono (ih y (h.2 y)) (Nat.sub_le ..)
    | none => exact ⟨(Bool.toNat_le _).trans h.1, fun r => Law.calls_mono (ih r (h.2 r))
        (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
theorem calls_looks {c} (l : List X) {n} (h : l.length ≤ n) : Law.Calls c (looks (Y := Y) l) n := by
  induction l generalizing n with
  | nil => trivial
  | cons x l ih =>
    have := Bool.toNat_le (c (.look x)); simp at h
    exact ⟨by omega, fun _ => ih (by omega)⟩
theorem steps_none {p : Db X Y β} {c} (a : ∀ x, c (.ask x) = false) (l : ∀ x, c (.look x) = false) : Law.Calls c p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => rcases x with _ | _ | j; exacts [⟨by simp [a], by simpa using ih⟩, ⟨by simp [l], by simpa using ih⟩, j.elim]
theorem layer_fits (A : I → Program X Y α) {n₁ n₂ n₃ : ℕ} (h₁ : Calls pre n₁) (h₂ : ∀ i a, Calls (post i a) n₂)
    (h₃ : ∀ b, (pts b).length ≤ n₃) {a c} (ha : ∀ x, a (.ask x) = true) :
    (relayOf (layer F pre post pts) none).Fits (Frame.mark fun _ => true) a c (framed A) 1 (n₁ + n₂ + n₃) := by
  refine fits_relayOf _ _ (fun x s _ => ⟨up (asks F x), plain_up ?_, rfl⟩) fun _ => ?_
  · unfold asks; cases F x
    · exact ⟨ha x, Nat.one_pos, fun _ => trivial⟩
    · trivial
  refine Law.spends_of_calls (calls_up (Law.calls_map.2 (calls_asks F h₁))) (by omega) fun y m l => ?_
  generalize A y.1 = p
  induction p with
  | ret a =>
    show Law.Calls _ (Option.elim y.2 _ _) m
    cases y.2 with
    | none => trivial
    | some i =>
      exact calls_up (Law.calls_bind.2 (Law.spends_of_calls (calls_asks F (h₂ i a)) (by omega) fun b m' l' =>
        calls_looks _ ((h₃ b).trans (by omega))))
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact (if_pos rfl).mpr ih

variable [Fintype Y] [Nonempty Y] (Γ : Game X Y Empty Unit σ ι)
omit [Fintype Y] [Nonempty Y] in
theorem serve_asks (p : Program X Y β) (u) : (p.via (asks F)).serve (answer Γ) u = (·, u) <$> p.via (reads F) := by
  rw [Common.serve_via, ← Hop.Rule.serve_via]
  refine congrArg (p.serve · u) (funext fun x => funext fun u => ?_)
  unfold asks reads; cases F x <;> rfl
/-- The record of a list of points under g. -/
def record (g : X → Y) (l : List X) : Entries X Y := (l.map fun x => (x, g x)).toFinset
omit [Fintype Y] [Nonempty Y] in
theorem mem_record {g : X → Y} {l : List X} {x} (h : x ∈ l) : (x, g x) ∈ record g l :=
  List.mem_toFinset.2 (List.mem_map_of_mem h)
omit [Fintype Y] [Nonempty Y] in
theorem fixed_looks (g : X → Y) (l : List X) (s D) :
    fixed g ((looks l).serve (answer Γ) (s, D)) = .pure (true, s, record g l ∪ D) := by
  induction l generalizing D with
  | nil => simp [record]; rfl
  | cons x l ih =>
    refine (ih (insert (x, g x) D)).trans (congrArg (fun D => PMF.pure (true, s, D)) ?_)
    ext; simp [record]
omit [Fintype Y] [Nonempty Y] in
theorem fixed_reads (g : X → Y) (p : Program X Y β) : fixed g (p.via (reads F)) = fixed (fun x => (F x).getD (g x)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show fixed g ((reads F x).bind _) = fixed _ (k ((F x).getD (g x)))
    unfold reads; cases F x <;> exact ih _
theorem lazy_reads (p : Program X Y β) : random (p.via (reads F)) = lazy (fun _ => unif Y) p F := ext_mean fun φ => by
  let : MeasurableSpace Y := ⊤
  have : DiscreteMeasurableSpace Y := ⟨fun _ => trivial⟩
  change avg (lazy _ _ _) φ = avg _ φ
  rw [lazy_eq_integral, lazy_eq_integral]
  simp only [fixed_reads]; rfl
/-- A test φ on the last value and the oracle, which implies the event E on the record, has at most the chance of E. -/
theorem bridge (F : σ → X → Option Y) (pts : σ → β → List X) (A : I → Program X Y α) (test : σ → β → Program X Y Prop)
    (φ : σ → β → (X → Y) → Prop) (ht : ∀ s b g, fixed g (test s b) = .pure (φ s b g)) (E : σ → Entries X Y → Prop)
    (hE : ∀ s ∈ Γ.start.support, ∀ b g, φ s b (fun x => (F s x).getD (g x)) → E s (record g (pts s b))) :
    (mean Γ.start fun s => mean (lazy (fun _ => unif Y) ((pre >>= fun i => A i >>= post i) >>= test s) (F s)) ind).toReal ≤
      chance Γ (fun s => (fun _ => ()) <$> (relayOf (layer (F s) pre post (pts s)) none).run (framed A)) E := by
  simp only [run_relayOf, layer_run]
  generalize (pre >>= fun i => A i >>= post i) = G
  have e : (mean Γ.start fun s => mean (lazy (fun _ => unif Y) (G >>= test s) (F s)) ind) =
      mean (random (sample Γ.start >>= fun s => (G >>= test s).via (reads (F s)))) ind := by
    show _ = mean (Γ.start.bind fun s => lazy _ ((G >>= test s).via (reads (F s))) _) ind
    rw [mean_bind]
    exact mean_congr _ fun s _ => by rw [← lazy_reads]; rfl
  rw [e, chance, pr_mean]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (random_le fun g => ?_)
  show mean (Γ.start.bind fun s => fixed g _) _ ≤ mean (Γ.start.bind fun s => fixed g _) _
  rw [mean_bind, mean_bind]
  refine mean_mono _ fun s hs => ?_
  simp only [Prog.bind_ret_left, fixed_reads, fixed_seq, Bias.fixed_map, ht, Common.serve_map, serve_seq, serve_asks, bind_map_left, fixed_looks,
    mean_bind, mean_map, mean_pure]
  exact mean_mono _ fun b _ => ind_mono fun h => by simpa using hE s hs b g h
end Vrf.Hash.SelfSalt
