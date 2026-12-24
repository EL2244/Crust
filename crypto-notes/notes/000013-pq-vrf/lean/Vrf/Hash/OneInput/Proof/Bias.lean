import Vrf.Hash.OneInput.Proof.Unique
/-! The verifier is in the class of the bound on bias. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Vrf.Core Function Quantum.Textbook Bias
variable {Msg X P α : Type} {s : Shape Msg}

def holds : s.Pt → Node → Prop
  | .step _ _ _ a, y => y = a
  | .leaf _ _ _ a, y => ∃ i, y = a i
  | .parent l r, y => y = l ∨ y = r
  | _, _ => False
def inner : s.Pt → Prop | .digest .. | .output .. => False | _ => True
variable (g : s.Pt → Node)
theorem mem_pick {pk c r m x} (h : x ∈ (pick s (noted g) pk c r m).2) : ∃ t, x = .digest pk (ix c) r m t := by
  simp only [pick, choose, Log.bind_snd, Log.pure_snd, List.append_nil] at h
  obtain ⟨t, h⟩ := mem_find h
  exact ⟨_, List.mem_singleton.1 h⟩
theorem leads_root (t c d π) : Leads g inner holds (root s (noted g) t c d π) := by
  have up (y) : Leads g inner holds (top g t c π y) :=
    have := leads_climb (g := g) (ok := inner) (holds := holds) (pt := fun _ _ => Point.parent)
      (fun _ _ _ _ => ⟨trivial, Or.inl rfl, Or.inr rfl⟩) 0 c (g (.leaf t (ix c) π.1 y)) π.2.2
    (Leads.noted (x := Point.leaf ..) trivial).bind this.1 this.2
  intro x hx
  rcases (mem_root g).1 hx with ⟨i, h⟩ | h
  · obtain ⟨a, b⟩ := (leads_walk (g := g) (ok := inner) (holds := holds)
      (pt := fun k x => Point.step t (ix (32 * c + i)) (.ofNat _ (s.top - 1 - k)) x) (fun _ _ => ⟨trivial, rfl⟩) _ _).1 x h
    refine ⟨a, .inr (b.elim (fun b => ⟨_, (mem_root g).2 (.inr List.mem_cons_self), i, b⟩)
      fun ⟨y, u, v⟩ => ⟨y, (mem_root g).2 (.inl ⟨i, u⟩), v⟩)⟩
  · obtain ⟨a, b⟩ := up _ x h
    exact ⟨a, b.imp (·.trans ((root_top ..).symm.trans (root_noted ..).symm)) fun ⟨y, u, v⟩ => ⟨y, (mem_root g).2 (.inr u), v⟩⟩
def opens {M : Type → Type _} [Monad M] (H : s.Pt → M Node) (pk : Key) (c : ℕ) (m : Msg) (t : Ix) (π : s.Proof) : M Bool :=
  if π.2.2.length = s.h then do
    (← pick s H pk c π.1 m).elim (pure false) fun z => do
      pure (decide ((← root s H pk.salt c z.2 π) = pk.root ∧ t = ix (if s.counter then z.1 else 0)))
  else pure false
theorem opens_log {pk c m t π} : (opens (noted g) pk c m t π).1 = true ↔ π.2.2.length = s.h ∧ ∃ z, pickI s g pk c π.1 m = some z ∧
    rootI s g pk.salt c z.2 π = pk.root ∧ t = ix (if s.counter then z.1 else 0) ∧
    (opens (noted g) pk c m t π).2 = (pick s (noted g) pk c π.1 m).2 ++ (root s (noted g) pk.salt c z.2 π).2 := by
  unfold opens; split
  · rw [Log.bind_fst, Log.bind_snd, pick_noted]
    cases pickI s g pk c π.1 m <;> simp [*, root_noted]
  · simp [*]
variable (e : s.Pt ↪ X) (hh : s.h ≤ 32)
theorem run_opens (H : X → Node) (pk c m t π) : Bias.run H (opens (oracle e) pk c m t π) =
    some ((opens (noted (H ∘ e)) pk c m t π).1, (opens (noted (H ∘ e)) pk c m t π).2.map e) :=
  have h (x) : (Bias.logged e H).rel (oracle e x) (noted (H ∘ e) x) := rfl
  (Bias.logged e H).ite ((Bias.logged e H).bind (sim_pick s _ h ..) fun
    | none => (Bias.logged e H).pure _
    | some _ => (Bias.logged e H).bind (sim_root s _ h ..) fun _ => (Bias.logged e H).pure _) ((Bias.logged e H).pure _)
@[reducible] def paths : Paths X Node Key (s.Slot × Msg) where
  Dg := Str s.n × Ix
  Sec := Ix × Str s.n × (Fin s.v → Node)
  Pf := List Node
  keyed := ⟨fun u => e (u.2.elim (fun d => .digest u.1.1 (ix u.1.2.1) d.1 u.1.2.2 d.2)
      fun x => .output u.1.1 (ix u.1.2.1) x.1 x.2.1 x.2.2 u.1.2.2), by
    rintro ⟨⟨_, c, _⟩, ⟨_, _⟩ | ⟨_, _, _⟩⟩ ⟨⟨_, c', _⟩, ⟨_, _⟩ | ⟨_, _, _⟩⟩ h <;> have h := e.injective h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, Point.digest.injEq, Point.output.injEq] at h <;>
      cases Fin.ext (ix_inj (fin_lt hh c) (fin_lt hh c') h.2.1) <;> simp [h]⟩
  opens a x π := opens (oracle e) a.1 a.2.1 a.2.2 x.1 (x.2.1, x.2.2, π)
  feeds _ y := Sum.elim (fun x => ∃ p, x = e p ∧ holds p y) fun pk => y = pk.root
theorem paths_ok : (paths e hh).Ok ((max s.v 2 : ℕ) / 2 ^ 256) := by
  have pl p (hp : inner p) : (paths e hh).Plain (e p) := by rintro ⟨⟨a, _ | _⟩, k⟩ <;> exact (e.injective k ▸ hp : inner _)
  have dg (a : Key × s.Slot × Msg) (r t) : e (.digest a.1 (ix a.2.1) r a.2.2 t) = (paths e hh).keyed (a, .inl (r, t)) := rfl
  have runs {H a x T} (h : (paths e hh).Opens H a x T) : ∃ π z, π.length = s.h ∧ pickI s (H ∘ e) a.1 a.2.1 x.2.1 a.2.2 = some z ∧
      rootI s (H ∘ e) a.1.salt a.2.1 z.2 (x.2.1, x.2.2, π) = a.1.root ∧ x.1 = ix (if s.counter then z.1 else 0) ∧
      T = ((pick s (noted (H ∘ e)) a.1 a.2.1 x.2.1 a.2.2).2 ++ (root s (noted (H ∘ e)) a.1.salt a.2.1 z.2 (x.2.1, x.2.2, π)).2).map e := by
    obtain ⟨π, r⟩ := h
    obtain ⟨u, v⟩ := Prod.ext_iff.1 (Option.some.inj ((run_opens e ..).symm.trans r))
    obtain ⟨l, z, b, c, d, f⟩ := (opens_log _).1 u
    exact ⟨π, z, l, b, c, d, by rw [← f]; exact v.symm⟩
  have one (y : Node) : pr (unif Node) (· = y) ≤ 1 / 2 ^ 256 := by rw [pr_eq_value, card_node]
  have many {k} (f : Fin k → Node) (h : k ≤ max s.v 2) : pr (unif Node) (fun y => ∃ i, y = f i) ≤ (max s.v 2 : ℕ) / 2 ^ 256 := by
    refine ((pr_mono _ fun y ⟨i, h⟩ => ⟨i, Finset.mem_univ _, h⟩).trans (pr_exists Finset.univ _ _ fun i _ => one (f i))).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, mul_one_div]; gcongr
  refine ⟨⟨inferInstance, inferInstance, inferInstance⟩, fun H a x T h y hy => ?_, fun H a x T h y hy p => ?_,
    fun H a x T x' T' h h' => ?_, by positivity, ?_⟩
  · obtain ⟨π, z, -, -, -, -, rfl⟩ := runs h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact (List.mem_append.1 hp).symm.imp (fun b => pl p (leads_root _ _ _ _ _ p b).1) fun b =>
      let ⟨t, b⟩ := mem_pick _ b; ⟨_, b ▸ dg ..⟩
  · obtain ⟨π, z, -, -, r, -, rfl⟩ := runs h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    rcases List.mem_append.1 hq with b | b
    · obtain ⟨t, rfl⟩ := mem_pick _ b; exact absurd ⟨_, (dg ..).symm⟩ p
    · exact (leads_root _ _ _ _ _ q b).2.imp (·.trans ((root_noted ..).trans r)) fun ⟨q', u, v⟩ =>
        ⟨_, List.mem_map_of_mem (List.mem_append_right _ u), pl q' (leads_root _ _ _ _ _ q' u).1, q', rfl, v⟩
  · obtain ⟨π, z, l, p, r, t, rfl⟩ := runs h
    obtain ⟨π', z', l', p', r', t', rfl⟩ := runs h'
    have k (u : x.2.1 = x'.2.1) : z = z' := by rw [u, p'] at p; cases p; rfl
    refine (roots_meet _ (π := (x.2.1, x.2.2, π)) (π' := (x'.2.1, x'.2.2, π')) (l.trans l'.symm) (r.trans r'.symm)
      fun u => by rw [k u]).imp (fun u => ?_) fun ⟨y, u, y', v, w⟩ => ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ u)),
        _, List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ v)), pl _ (leads_root _ _ _ _ _ _ u).1,
        pl _ (leads_root _ _ _ _ _ _ v).1, e.injective.ne w.1, w.2⟩
    obtain ⟨u, v⟩ := Prod.ext_iff.1 u
    exact Prod.ext (by rw [t, t', k u]) (Prod.ext u (Prod.ext_iff.1 v).1)
  · rintro x (t | pk)
    · by_cases k : ∃ p, t = e p
      · obtain ⟨p, rfl⟩ := k
        obtain ⟨k, f, l, b⟩ : ∃ (k : ℕ) (f : Fin k → Node), k ≤ max s.v 2 ∧ ∀ y, holds p y → ∃ i, y = f i := by
          cases p with
          | step _ _ _ a => exact ⟨1, ![a], by omega, fun _ h => ⟨0, h⟩⟩
          | leaf _ _ _ a => exact ⟨_, a, by omega, fun _ => id⟩
          | parent l r => exact ⟨2, ![l, r], by omega, fun _ h => h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩
          | _ => exact ⟨0, ![], by omega, fun _ => False.elim⟩
        exact (pr_mono _ fun y ⟨p', u, v⟩ => b y (e.injective u ▸ v)).trans (many f l)
      · exact (pr_false _ fun y ⟨p, u, _⟩ => k ⟨p, u⟩).trans_le (by positivity)
    · exact (pr_mono _ fun y h => ⟨0, h⟩).trans (many ![pk.root] (by omega))
def plainCost (X : Type) : Cost (Prog X (Nodes X)) := ⟨fun p n => Law.Plain (fun _ => true) p n, fun _ => trivial, Law.Plain.bind, Law.Plain.mono⟩
theorem unbiased : Unbiased := fun _ X _ s e hh => by
  have := Bias.main.2.2.1 X Node _ _ _ (fun pk x π => verify s (oracle e) pk x.1 x.2 π) (paths e hh) (calls s) _ (paths_ok e hh)
    fun pk x π => ⟨_, fun _ => rfl, (cost_verify (plainCost X) (plain_oracle e) ..).bind (b := 0) fun _ => trivial, fun H L T r z hz => ?_⟩
  · rwa [card_node, ← add_div, ← Nat.cast_one, ← Nat.cast_add] at this
  rw [run_map, show Bias.run H _ = _ from sim_verify s (Bias.logged e H) (H := oracle e) (H' := noted (H ∘ e)) (fun _ => rfl) pk x.1 x.2 π] at r
  cases r
  dsimp only at hz ⊢
  rw [show (verify s (noted (H ∘ e)) pk x.1 x.2 π).1 = _ from sim_verify s (Sim.value _) (H := noted (H ∘ e)) (H' := H ∘ e) (fun _ => rfl) ..] at hz
  obtain ⟨y, a, rfl⟩ : ∃ y, verifyI s (H ∘ e) pk x.1 x.2 π = some y ∧ ((), y) = z := by simpa using hz
  obtain ⟨l, z, p, r, rfl⟩ := (verify_some ..).1 a
  have f : (opens (noted (H ∘ e)) pk x.1 x.2 (ix (if s.counter then z.1 else 0)) π).2 =
      (pick s (noted (H ∘ e)) pk x.1 π.1 x.2).2 ++ (root s (noted (H ∘ e)) pk.salt x.1 z.2 π).2 := by
    rw [opens, if_pos l, Log.bind_snd, pick_noted, p]; simp
  rw [verify_log _ l p r]
  refine ⟨_, rfl, (ix (if s.counter then z.1 else 0), π.1, π.2.1), _, List.mem_map_of_mem (by simp), rfl,
    ⟨π.2.2, (run_opens e ..).trans (by rw [(opens_log _).2 ⟨l, z, p, r, rfl, f⟩])⟩, fun y hy _ => ?_⟩
  rw [f] at hy; rw [← List.append_assoc, List.map_append]; exact List.mem_append_left _ hy
end Vrf.Hash.OneInput
