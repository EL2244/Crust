import Vrf.Hash.Lms.Witness.Claims
import Vrf.Hash.Lms.Main
/-! # The two broken verifiers fork -/
noncomputable section
namespace Vrf.Hash.Lms.Witness
open Classical Common Vrf.Core
variable {Sg Msg X P : Type}

/-- Two accepted proofs fork, unless a named pair of points collides. -/
theorem forks_ge (e : P ↪ X) (V : Verifier X (Nodes X)) (A) (B : Prog X (Nodes X) (P × P)) {N : ℕ} (hB : Law.Calls All B N)
    (h : ∀ g, ∃ c p u v w, fixed g (A ()) = .pure (c, p) ∧ fixed g (V.verify c.1 c.2.1 c.2.2) = .pure (some v) ∧
      fixed g (V.verify c.1 c.2.1 p) = .pure (some w) ∧ fixed g B = .pure u ∧ (v = w → Collides (g ∘ e) u)) :
    1 - birthday (N + 2 : ℕ) ≤ V.forks (rom X) A := by
  have r := (rare_of e (win := fun A => collision (rom X) (oracle e) ((finally' fun _ : Unit => B).run A ())) (fun _ => le_rfl)
    (adds_finally fun _ => hB)).1 (fun _ => pure ()) 0 trivial
  have t : (rom X).Pr (pure True) ≤ V.forks (rom X) A + collision (rom X) (oracle e) B := tabled_le₂ (tabled_rom X) fun g => by
    obtain ⟨c, p, u, v, w, a, b, b', k, n⟩ := h g
    rw [fixed_collision, k, PMF.pure_bind]
    simp only [fixed_bind, a, b, b', PMF.pure_bind, fixed_pure]
    by_cases z : v = w
    · exact (pure_true_le fun _ => n z).trans le_add_self
    · exact (pure_true_le fun _ => by simpa using z).trans le_self_add
  simp only [run_finally, pure_bind, Nat.cast_zero, zero_add] at r
  simp only [Env.Pr, Env.law_pure, PMF.pure_apply, if_true, ENNReal.toReal_one] at t
  linarith
variable (s : Shape)
section
variable {M : Type → Type _} [Monad M] [LawfulMonad M] (C : Cost M) {H : Point s.p Sg Msg → M Node} (h : ∀ x, C.le (H x) 1)
include h
omit [LawfulMonad M] in
theorem cost_values (k id q d) : C.le (values s H k id q d) (s.p * (s.top + 1)) :=
  C.each fun i => C.mono (C.bind (a := 1) (by cases k; exacts [h _, C.mono (C.pure _) zero_le_one]) fun _ => C.walk (fun _ _ => h _) ..)
    (by have := (d i).2; omega)
omit [LawfulMonad M] in
theorem cost_once (k id q) : C.le (once s H k id q) (s.p * (s.top + 1) + 1) := C.bind (cost_values s C h ..) fun _ => h _
omit [LawfulMonad M] in
theorem cost_leaf (k id q) : C.le (leaf s H k id q) (s.p * (s.top + 1) + 2) := C.bind (b := 1) (cost_once s C h ..) fun _ => h _
theorem cost_key (k id) : C.le (key s H k id) (made s) :=
  C.map _ (C.mono (C.node (fun _ _ _ _ => h _) (cost_leaf s C h _ _) ..) (by
    unfold made; generalize s.p * (s.top + 1) = a; generalize 2 ^ s.h = b; rw [mul_comm b, add_mul, add_mul]; omega))
theorem cost_sign (k pk q msg c) : C.le (sign s H k pk q msg c) (made s) :=
  C.mono (C.bind (h _) fun _ => C.bind (cost_values s C h ..) fun _ =>
    C.bind_pure (C.siblings (fun _ _ _ _ => h _) (cost_leaf s C h _ _) ..)) (by
    unfold made; generalize s.p * (s.top + 1) = a
    obtain ⟨b, k⟩ : ∃ b, 2 ^ s.h = b + 1 := ⟨_, (Nat.sub_add_cancel (Nat.two_pow_pos _)).symm⟩
    rw [k, Nat.add_sub_cancel]; nlinarith)
end

section
variable {M : Type → Type _} [Monad M] (H : Point s.p Sg Msg → M Node) (pk : Key) (q : ℕ) (m : Msg)
/-- The key from its chain ends, and the output. -/
def close (id : Half) (a : ℕ) (y : Fin s.p → Node) : M Node := H (.pub id (ix q) y) >>= fun K => H (.output pk (ix a) K m)
def ends (d y : Node) : M (Fin s.p → Node) := each s.p fun i => run s H pk.salt q i (s.digits d i) s.top y
def tail (d y : Node) (z : Fin s.p → Node) : M Node := run s H pk.salt q 0 (s.digits d ⟨0, s.hp.1⟩) s.top y >>= fun w =>
  close s H pk q m pk.salt q (Function.update z ⟨0, s.hp.1⟩ w)
end
theorem meet_close (g : Point s.p Sg Msg → Node) (pk q m id id' a y y') :
    Meet g (close s (noted g) pk q m id a y) (close s (noted g) pk q m id' a y') (id = id' ∧ y = y') :=
  (Meet.bind (g := g) (E' := True) (.noted (.pub id (ix q) y) (.pub id' (ix q) y'))
    ((Meet.noted (g := g) (.output pk (ix a) _ m) (.output pk (ix a) _ m)).mono
    fun h => ⟨(Point.output.inj h).2.2.1, trivial⟩)).mono fun h => ⟨(Point.pub.inj h.1).1, (Point.pub.inj h.1).2.2⟩
theorem needsRoot : NeedsRoot := fun Sg Msg X _ _ s e pk ⟨q, m⟩ msg => by
  have c (p) : (Cost.calls _ All).le (oracle e p) 1 := ⟨le_rfl, fun _ => trivial⟩
  have ce (d y) : Law.Calls All (ends s (oracle e) pk q d y) (s.p * s.top) :=
    (Cost.calls _ All).each fun _ => (Cost.calls _ All).mono ((Cost.calls _ All).walk (fun _ _ => c _) ..) (by omega)
  have l (d y z) : (Cost.state _ _ All).le (tail s (logged e) pk q m d y z) (s.top + (1 + 1)) :=
    (Cost.state _ _ All).bind ((Cost.state _ _ All).mono ((Cost.state _ _ All).walk (fun _ _ => cost_logged e _) _ _) (by omega)) fun _ =>
      (Cost.state _ _ All).bind (cost_logged e _) fun _ => cost_logged e _
  refine forks_ge e _ _ (do
      let d ← oracle e (.digest pk.salt (ix q) 0 msg); let z ← ends s (oracle e) pk q d 0; let z' ← ends s (oracle e) pk q d 1
      compare (tail s (logged e) pk q m d 0 z) (tail s (logged e) pk q m d 1 z') (.leaf 0 0 0))
    (Law.calls_mono (calls_seq (c _) fun _ => calls_seq (ce ..) fun _ => calls_seq (ce ..) fun _ =>
        calls_compare _ (l _ _ _) (l _ _ _)) ?_) fun g => ?_
  · have : s.top ≤ s.p * s.top := Nat.le_mul_of_pos_left _ s.hp.1
    unfold calls; omega
  have h (p) : (Sim.fixed g).rel (oracle e p) ((g ∘ e) p) := rfl
  have fe (d y) : fixed g (ends s (oracle e) pk q d y) = .pure (ends s (M := Id) (g ∘ e) pk q d y) :=
    (Sim.fixed g).each fun _ => (Sim.fixed g).walk (fun _ _ => h _) ..
  have fv (π) : fixed g ((rootless s e).verify pk (q, m) π) = .pure (some (g (e (.output pk (ix q) (extractI s (g ∘ e) pk.salt q π) m)))) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) (sim_extract s _ h ..)).trans (PMF.pure_bind ..))
  have sl (d y z) : (Sim.logged _ g).rel (tail s (logged e) pk q m d y z) (tail s (noted (g ∘ e)) pk q m d y z) :=
    (Sim.logged _ g).bind ((Sim.logged _ g).walk (fun _ _ => sim_logged e g _) _ _) fun _ =>
      (Sim.logged _ g).bind (sim_logged e g _) fun _ => sim_logged e g _
  let d := g (e (.digest pk.salt (ix q) 0 msg))
  have val (y) : (tail s (noted (g ∘ e)) pk q m d y (ends s (M := Id) (g ∘ e) pk q d y)).1 =
      g (e (.output pk (ix q) (extractI s (g ∘ e) pk.salt q (msg, 0, fun _ => y, [])) m)) := by
    refine congrArg (fun z => g (e (.output pk (ix q) (g (e (.pub pk.salt (ix q) z))) m))) (Function.update_eq_self_iff.2 ?_)
    rw [ends, each_id]
    exact (Sim.value _).walk (fun _ _ => rfl) ..
  refine ⟨_, _, _, _, _, rfl, fv _, fv _, by
    simp only [fixed_bind, fe, PMF.pure_bind, fixed_compare _ (sl _ _ _) (sl _ _ _)]; exact PMF.pure_bind .., fun z => ?_⟩
  obtain ⟨w, u, v, -⟩ :=
      (Meet.bind (E' := True) (Meet.walk (g := g ∘ e) (fun _ _ _ h => by injection h) _ 0 1) ((meet_close s (g ∘ e) ..).mono fun h =>
    ⟨by simpa using congrFun h.2 ⟨0, s.hp.1⟩, trivial⟩)).collides ((val 0).trans (z.trans (val 1).symm)) fun n => absurd n.1 (by decide)
  exact (congrArg (fun o => Collides (g ∘ e) (Option.getD o _)) u).mpr v
theorem lower_sign (g : Point s.p Key Msg → Node) (k id a) (q q' : Fin (2 ^ s.h)) (m) : let pk := key s (M := Id) g k id
    lower s (M := Id) g pk q q' m (sign s (M := Id) g k pk q (key s (M := Id) g k a) 0)
        (sign s (M := Id) g k (key s (M := Id) g k a) q' 0 0) =
      some (close s (M := Id) g pk q' m a (2 ^ s.h * q + q') (values s (M := Id) g k a q' fun _ => .last _)) := by
  have u := correct.1 _ _ s g k id q m (key s (M := Id) g k a) 0
  have v := correct.1 _ _ s g k a q' m 0 0
  refine (if_pos ⟨fun n => (nomatch u.symm.trans n), fun n => (nomatch v.symm.trans n)⟩).trans ?_
  exact congrArg (fun K => some (g (.output _ _ K m))) ((congrArg (extractI s g · _ _) (Table.salt_append ..)).trans (extract_sign ..))
theorem twoLevels : TwoLevels := fun Msg X s e k id a b ⟨⟨q, q'⟩, m⟩ ne => by
  have c (p) : (Cost.calls _ All).le (oracle e p) 1 := ⟨le_rfl, fun _ => trivial⟩
  have l (a n y pk) : (Cost.state _ _ All).le (close s (logged e) pk q' m a n y) (1 + 1) :=
    (Cost.state _ _ All).bind (cost_logged e _) fun _ => cost_logged e _
  have π (pk a) : Law.Calls All (do let low ← key s (oracle e) k a; pure (← sign s (oracle e) k pk q low 0,
      ← sign s (oracle e) k low q' 0 0))
      (made s + (made s + made s)) :=
    calls_seq (cost_key s _ c ..) fun _ => calls_seq (cost_sign s _ c ..) fun _ => (Cost.calls _ All).bind_pure (cost_sign s _ c ..)
  refine ⟨Law.calls_mono (calls_seq (cost_key s _ c ..) fun _ => calls_seq (π ..) fun _ => (Cost.calls _ All).bind_pure (π ..)) (by omega),
    forks_ge e _ _ (do
      let pk ← key s (oracle e) k id; let y ← values s (oracle e) k a q' fun _ => .last _;
      let y' ← values s (oracle e) k b q' fun _ => .last _
      compare (close s (logged e) pk q' m a (2 ^ s.h * q + q') y) (close s (logged e) pk q' m b (2 ^ s.h * q + q') y') (.leaf 0 0 0))
    (Law.calls_mono (calls_seq (cost_key s _ c ..) fun _ => calls_seq (cost_values s _ c ..) fun _ =>
        calls_seq (cost_values s _ c ..) fun _ =>
      calls_compare _ (l _ _ _ _) (l _ _ _ _)) ?_) fun g => ?_⟩
  · have : s.p * (s.top + 1) + 3 ≤ made s := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have h (p) : (Sim.fixed g).rel (oracle e p) ((g ∘ e) p) := rfl
  have fk (a) : fixed g _ = _ := sim_key s _ h k a
  have fs (pk q x c) : fixed g _ = _ := sim_sign s _ h k pk q x c
  have fv (a) : fixed g _ = _ := sim_values s _ h k a q' fun _ => .last _
  have fl (pk π π') : fixed g (lower s (oracle e) pk q q' m π π') = .pure (lower s (M := Id) (g ∘ e) pk q q' m π π') :=
    (Sim.fixed g).bind (sim_verify s _ h ..) fun _ => (Sim.fixed g).bind (sim_verify s _ h ..) fun _ =>
      (Sim.fixed g).bind (sim_extract s _ h ..) fun _ => (Sim.fixed g).ite ((Sim.fixed g).map _ (h _)) rfl
  have sl (pk a n y) : (Sim.logged _ g).rel (close s (logged e) pk q' m a n y) (close s (noted (g ∘ e)) pk q' m a n y) :=
    (Sim.logged _ g).bind (sim_logged e g _) fun _ => sim_logged e g _
  refine ⟨_, _, _, _, _, by simp only [resigns, fixed_bind, fk, fs, PMF.pure_bind, fixed_pure]; rfl,
      (fl ..).trans (congrArg _ (lower_sign ..)),
    (fl ..).trans (congrArg _ (lower_sign ..)), by
      simp only [fixed_bind, fk, fv, PMF.pure_bind, fixed_compare _ (sl _ _ _ _) (sl _ _ _ _)]; rfl, fun z => ?_⟩
  obtain ⟨w, u, v, -⟩ := (meet_close s (g ∘ e) ..).collides z fun n => ne n.1
  rwa [u]
end Vrf.Hash.Lms.Witness
